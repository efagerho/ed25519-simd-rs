(* Refinement of the instructions between block terminators. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.regions.Blocks sym.regions.WordBounds sym.regions.FlatMemory core.theory.Alignment.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Images BlockWalk.
From Machine Require Import sym.cursors.Correspond sym.regions.Transfers sym.regions.Buffers.
From Machine Require sym.cursors.ScalarSim.
From Machine.sym.assembly Require Kernel.
Import ListNotations.
Local Open Scope Z_scope.

Definition line i : BlockWalk.instruction := (length (encode i),i).
Definition code p op := map line (op_instrs p op).

Lemma code_bytes p op : BlockWalk.bytes (code p op) = Z.of_nat (length (op_bytes p op)).
Proof.
  unfold code, op_bytes. induction (op_instrs p op) as [|i ops IH]; [reflexivity|].
  unfold BlockWalk.bytes in *. cbn [map flat_map fold_right line fst]. now rewrite length_app, Nat2Z.inj_add, IH.
Qed.


(* Region arithmetic and its scalar control instructions preserve the physical
   opmask bank. A caller may still have live mask bits across an IFMA call. *)
Definition keeps_masks i := forall pol next s t,exec pol i next s=Some t -> kmasks t=kmasks s.
Lemma fragment_masks i k : Instructions.to_core i=Some k -> keeps_masks k.
Proof.
 destruct i as [dst op];destruct op;cbn [Instructions.to_core];
 repeat match goal with |- context [Instructions.core_mem ?b ?d] => destruct (Instructions.core_mem b d) end;
 cbn [option_map];try discriminate;intros [= <-] pol next s t;
 cbn [Instructions.core_vreg exec];intros [= <-];reflexivity.
Qed.

Lemma operation_masks p op : Forall keeps_masks (op_instrs p op).
Proof.
 destruct op;cbn [op_instrs];try (constructor;[|constructor]);unfold keeps_masks;
 try (intros pol next s t;cbn [exec alu_result writes_result];intros [= <-];reflexivity).
 - destruct subtract;intros pol next s t;cbn [exec alu_result writes_result];intros [= <-];reflexivity.
 - intros pol next s t;cbn [exec];unfold store;destruct (permitted _ _ _);[intros [= <-];reflexivity|discriminate].
 - apply Forall_forall;intros k I. apply in_flat_map in I as [i [_ I]].
   destruct (Instructions.to_core i) as [c|] eqn:C;[|contradiction].
   destruct I as [<-|[]];apply (fragment_masks _ _ C).
Qed.

Lemma execute_masks pol slide o ops s t : Forall keeps_masks ops ->
 execute pol slide o (map line ops) s=Some t -> kmasks t=kmasks s.
Proof.
 intros All;revert o s t;induction All as [|i ops Keep Tail IH];intros o s t.
 - intros [= <-];reflexivity.
 - cbn [map line execute];destruct (rip s=?w64(slide+o));[|discriminate].
   destruct (exec pol i _ s) as [u|] eqn:One;[|discriminate].
   intro Rest;rewrite (IH _ _ _ Rest);exact (Keep _ _ _ _ One).
Qed.

Definition matches loc c d flat s :=
  registers loc (Blocks.gpr c) s /\ flags c s /\ lanes d s /\ forall x, byte s x = flat x.

Lemma integer loc c s b n : registers loc (Blocks.gpr c) s -> gpr_words (Blocks.gpr c) ->
  (b<16)%nat -> Blocks.gpr c b = Int n -> reg s (ProgramLayout.gpr_nat b) = n.
Proof.
  intros R W B E. specialize (R (ProgramLayout.gpr_nat b)). rewrite Correspond.gn_gpr_nat, E in R by exact B.
  specialize (W b). rewrite E in W. rewrite R. exact (w64_small _ W).
Qed.

Definition scalar_op op := match op with
  | Mov32 _ _ | MovAbsRax _ | MovRaxImm32 _ | AdjustRsp _ _ | Lea _ _ _ | Dec32 _
  | MovReg _ _ | AlignRsp64 | Test32 _ _ | Cmp32Imm8 _ _ => true | _ => false end.
Definition alignment loc c op := match op with
  | AlignRsp64 => forall r d, Blocks.gpr c 4%nat = Ptr (r,d) -> origin loc r mod 64 = 0
  | _ => True end.


Lemma aligned origin d : origin mod 64 = 0 ->
  w64 (Z.land (w64 (origin+d)) (-64)) = w64 (origin+(d-d mod 64)).
Proof.
  intro Al. rewrite <- (aligned_region_and _ d Al). unfold w64.
  rewrite <- !ScalarSim.land_mod by lia. now rewrite Z.mod_mod by lia.
Qed.

Lemma scalar_step p l loc c op mid es s next pol i :
  scalar_op op = true -> op_instrs p op = [i] -> valid_op p op = true ->
  registers loc (Blocks.gpr c) s -> flags c s -> gpr_words (Blocks.gpr c) -> alignment loc c op ->
  exec_op p l c op = Some (mid,es) ->
  es = [] /\ exists t, exec pol i next s = Some t /\ rip t = w64 next /\
    registers loc (Blocks.gpr mid) t /\ flags mid t /\
    vecs t = vecs s /\ mem t = mem s /\ kmasks t = kmasks s.
Proof.
  intros Kind Code V R F Words Al E. destruct op; try discriminate; injection Code as <-;
    cbn [exec_op] in E.
  all: repeat match type of E with context [match ?x with _ => _ end] => destruct x eqn:? end;
    try discriminate; injection E as <- <-; split; [reflexivity|].
  all: try destruct subtract.
  all: eexists; split; [reflexivity|]; split; [reflexivity|].
  all: cbn [Blocks.gpr Blocks.zf set_gpr]; split.
  all: try solve [split; [exact F|repeat split; reflexivity]].
  all: try solve [split; [intros ? H; discriminate|repeat split; reflexivity]].
  - change (registers loc (Instructions.put (Blocks.gpr c) dst (Int (imm mod 2^32)))
            (set_reg s (ProgramLayout.gpr_nat dst) (trunc 32 imm))).
    replace dst with (gn (ProgramLayout.gpr_nat dst)) at 1 by
      (apply Correspond.gn_gpr_nat; cbn [valid_op] in V; apply andb_true_iff in V as [V _]; apply Nat.ltb_lt in V; lia).
    apply set_register; [exact R|reflexivity].
  - apply (set_register _ _ _ RAX); [exact R|reflexivity].
  - apply (set_register _ _ _ RSP); [exact R|].
    cbn [represents]. match goal with A : pointer_at c _ _ = Some _ |- _ =>
      pose proof (pointer_value _ _ _ RSP _ _ R A) as Ptr end.
    change (w64 (w64 ((reg s RSP mod 2^64) - (imm mod 2^64))) = w64 (address_of loc p0)).
    rewrite w64_idem. unfold w64. rewrite <-Zminus_mod.
    replace (reg s RSP - imm) with (reg s RSP + -imm) by ring. exact Ptr.
  - apply (set_register _ _ _ RSP); [exact R|].
    change (w64 (w64 ((reg s RSP mod 2^64) + (imm mod 2^64))) = w64 (address_of loc p0)).
    rewrite w64_idem. unfold w64. rewrite <-Zplus_mod.
    exact (pointer_value _ _ _ RSP _ _ R ltac:(eassumption)).
  - apply (set_register _ _ _ dst); [exact R|]. cbn [represents].
    unfold ea; rewrite w64_idem,Z.add_0_r,disp_value_for by lia.
    exact (pointer_value _ _ _ base _ _ R ltac:(eassumption)).
  - apply (set_register _ _ _ dst); [exact R|].
    specialize (R dst). change (Blocks.gpr c (gn dst)=Int bits) in Heqs0.
    specialize (Words (gn dst)). rewrite Heqs0 in R,Words.
    change (reg s dst=w64 bits) in R. now rewrite R,(w64_small bits Words).
  - split; [|repeat split; reflexivity]. intros b [= <-].
    specialize (R dst). change (Blocks.gpr c (gn dst)=Int bits) in Heqs0.
    specialize (Words (gn dst)). rewrite Heqs0 in R,Words.
    change (reg s dst=w64 bits) in R.
    change (Some (trunc 32 (reg s dst-1) =? 0) = Some (trunc 32 (bits-1) =? 0)).
    now rewrite R,(w64_small bits Words).
  - cbn [valid_op] in V. apply andb_true_iff in V as [D S]. apply Nat.ltb_lt in D,S.
    replace dst with (gn (ProgramLayout.gpr_nat dst)) at 1 by now apply Correspond.gn_gpr_nat.
    apply set_register; [exact R|]. change (represents loc (Blocks.gpr c src) (w64 (w64 (reg s (ProgramLayout.gpr_nat src))))).
    rewrite w64_idem,w64_small by apply w64_range. specialize (R (ProgramLayout.gpr_nat src)).
    now rewrite Correspond.gn_gpr_nat in R.
  - apply (set_register _ _ _ RSP); [exact R|].
    unfold pointer_at in Heqo. destruct (Blocks.gpr c 4%nat) as [|[r i]|] eqn:G; try discriminate.
    injection Heqo as <- <-. specialize (Al r i G). specialize (R RSP).
    change (represents loc (Blocks.gpr c 4%nat) (reg s RSP)) in R.
    rewrite G in R. change (reg s RSP = w64 (origin loc r+i)) in R.
    change (w64 (w64 (Z.land (reg s RSP) (-64))) = w64 (origin loc r+(i+0-(i+0) mod 64))).
    rewrite w64_idem,R,Z.add_0_r. now apply aligned.
  - apply (set_register _ _ _ RAX); [exact R|reflexivity].
  - exact R.
  - split; [|repeat split; reflexivity]. intros b [= <-].
    cbn [valid_op] in V; apply andb_true_iff in V as [B V]. apply Nat.ltb_lt in B.
    unfold unsigned in V; apply andb_true_iff in V as [Lo Hi]; apply Z.leb_le in Lo; apply Z.ltb_lt in Hi.
    pose proof (integer _ _ _ reg bits R Words ltac:(lia) Heqs0) as N.
    change (Some (trunc 32 (Z.land (State.reg s (ProgramLayout.gpr_nat reg)) mask) =? 0) =
       Some (Z.land (bits mod 2^32) mask =? 0)).
    rewrite N. unfold trunc. rewrite <-ScalarSim.land_mod by lia.
    now rewrite (Z.mod_small mask) by lia.
  - exact R.
  - split; [|repeat split; reflexivity]. intros b [= <-].
    cbn [valid_op] in V; apply andb_true_iff in V as [B _]. apply Nat.ltb_lt in B.
    pose proof (integer _ _ _ reg bits R Words ltac:(lia) Heqs0) as N.
    change (Some (((State.reg s (ProgramLayout.gpr_nat reg) mod 2^32 - imm mod 2^32) mod 2^32) =? 0) =
      Some (bits mod 2^32 =? imm mod 2^32)).
    rewrite N,ScalarSim.sub_zero; [reflexivity|apply Z.mod_pos_bound;lia|apply Z.mod_pos_bound;lia].
Qed.

Definition translates p op := match op with
  | VectorCode id => forallb Kernel.has_core (fragment_code p id) | _ => true end.

Lemma fragment_code_lines p id : translates p (VectorCode id) = true ->
  code p (VectorCode id) = map Kernel.line (fragment_code p id).
Proof.
  unfold translates,code. cbn [op_instrs]. induction (fragment_code p id) as [|v vs IH]; [reflexivity|].
  cbn [forallb]. rewrite andb_true_iff. intros [V Tail]. cbn [flat_map Kernel.line].
  unfold Kernel.has_core in V. destruct (to_core v) eqn:I; [|discriminate].
  cbn [app map]. rewrite IH by exact Tail. f_equal. unfold Kernel.line. now rewrite I.
Qed.

Definition stores loc pol es := forall r a, In (Blocks.Write r a) es -> permitted pol (address_of loc a) 64 = true.

Definition saved p loc es d flat := replay p loc (map DataOp es) d flat.

Lemma one pol base off s i t : rip s = w64 (base + off) ->
  exec pol i (base + off + Z.of_nat (length (encode i))) s = Some t ->
  BlockWalk.execute pol base off [line i] s = Some t.
Proof. intros P E. cbn [BlockWalk.execute line]. now rewrite P,Z.eqb_refl,E. Qed.

Lemma operation p l loc c d flat s off op mid es pol :
  valid_op p op = true -> translates p op = true -> gpr_words (Blocks.gpr c) ->
  matches loc c d flat s -> rip s = w64 (code_base loc + off) ->
  addresses loc l -> reads loc l d s -> alignment loc c op ->
  exec_op p l c op = Some (mid,es) -> stores loc pol es ->
  let lines := code p op in
  exists t, BlockWalk.execute pol (code_base loc) off lines s = Some t /\
    rip t = w64 (code_base loc + off + BlockWalk.bytes lines) /\
    matches loc mid (effects p es d) (saved p loc es d flat) t.
Proof.
  intros V Lift W [R [F [L Bytes]]] PC Addrs Read Al E Perm. cbn zeta.
  destruct (scalar_op op) eqn:Kind.
  { assert (I : exists i, op_instrs p op = [i]) by (destruct op; try discriminate; eexists; reflexivity).
    destruct I as [i I]. unfold code. rewrite I. cbn [map].
    destruct (scalar_step p l loc c op mid es s (code_base loc+off+Z.of_nat (length (encode i)))
      pol i Kind I V R F W Al E) as [-> [t [X [P [G [Z [Vec [Mem _]]]]]]]].
    exists t. split; [now apply one|]. split; [rewrite P; unfold BlockWalk.bytes; cbn [fold_right line fst]; now rewrite Z.add_0_r|].
    split; [exact G|]. split; [exact Z|]. split.
    - intros j z J. unfold lane. rewrite Vec. apply L; exact J.
    - intro x. unfold byte. rewrite Mem. apply Bytes. }
  destruct op; try discriminate.
  - (* Broadcast RAX into a vector. *)
    cbn [exec_op] in E; destruct (Blocks.gpr c 0%nat) as [n| |] eqn:G; try discriminate.
    injection E as <- <-. pose proof (integer _ _ _ 0 n R W ltac:(lia) G) as N.
    change (reg s RAX = n) in N. eexists. split; [apply one; [exact PC|reflexivity]|]. split.
    + rewrite rip_with_pc. unfold BlockWalk.bytes. cbn [code op_instrs map fold_right line fst]. now rewrite Z.add_0_r.
    + split; [exact R|]. split; [exact F|]. split; [|exact Bytes].
      intros j z J. rewrite lane_with_pc,lane_set_vec. cbn [effects fold_left apply_effect register_write Blocks.zmm].
      unfold put. rewrite Nat.eqb_sym. destruct (dst =? z)%nat; [now rewrite w64_small by apply w64_range|apply L;exact J].
  - (* An unaligned vector load. *)
    cbn [exec_op] in E. destruct (pointer_at c base disp) as [a|] eqn:A; [|discriminate].
    destruct (vector_ok l a false) eqn:Ok; [|discriminate]. injection E as <- <-.
    assert (B : (base<16)%nat) by (cbn [valid_op encodable] in V; repeat rewrite andb_true_iff in V; apply Nat.ltb_lt;tauto).
    destruct (load_row loc c d s dst base disp a pol
      (code_base loc+off+Z.of_nat (length (op_bytes p (LoadZmm dst base disp)))) R L B A (Addrs _ _ Ok) (fun j J => Read a j Ok J))
      as [t [X [P [[G [_ [Z [_ Mem]]]] Lt]]]].
    cbn [op_bytes op_instrs flat_map] in X,P. rewrite app_nil_r in X,P.
    exists t. split; [apply one;assumption|]. split.
    + rewrite P. unfold BlockWalk.bytes. cbn [code op_instrs map fold_right line fst]. now rewrite Z.add_0_r.
    + split; [intro g; unfold reg; rewrite G;apply R|]. split; [intros b H;rewrite Z;apply F,H|].
      split; [exact Lt|]. intro x. unfold byte. rewrite Mem. apply Bytes.
  - (* An unaligned vector store. *)
    cbn [exec_op] in E. destruct (pointer_at c base disp) as [a|] eqn:A; [|discriminate].
    destruct (vector_ok l a true) eqn:Ok; [|discriminate]. injection E as <- <-.
    assert (B : (base<16)%nat) by (cbn [valid_op encodable] in V; repeat rewrite andb_true_iff in V; apply Nat.ltb_lt;tauto).
    destruct (store_row loc c d s src base disp a pol
      (code_base loc+off+Z.of_nat (length (op_bytes p (StoreZmm src base disp)))) R L B A (Addrs _ _ Ok) (Perm src a (or_introl eq_refl)))
      as [t [X [P [G [Z [Vec [_ [_ Mem]]]]]]]].
    cbn [op_bytes op_instrs flat_map] in X,P. rewrite app_nil_r in X,P.
    exists t. split; [apply one;assumption|]. split.
    + rewrite P. unfold BlockWalk.bytes. cbn [code op_instrs map fold_right line fst]. now rewrite Z.add_0_r.
    + split; [intro g;unfold reg;rewrite G;apply R|]. split; [intros b H;rewrite Z;apply F,H|]. split.
      * intros j z J;unfold lane;rewrite Vec;apply L,J.
      * intro x. rewrite Mem. unfold saved. cbn [map replay write_event]. unfold write_bytes.
        destruct (_ && _)%bool; [reflexivity|apply Bytes].
  - (* Arithmetic with captured base registers. *)
    cbn [exec_op] in E. destruct (lookup_fragment p fragment) as [ops|] eqn:Find; [|discriminate].
    destruct (forallb _ (load_operands ops)) eqn:Refs; [|discriminate]. injection E as <- <-.
    assert (Ops : fragment_code p fragment = ops) by (unfold fragment_code;now rewrite Find).
    cbn [valid_op] in V. rewrite Find in V. rewrite fragment_code_lines by exact Lift. rewrite Ops.
    unfold translates in Lift. rewrite Ops in Lift.
    destruct (Kernel.execute_kernel pol (code_base loc) _ _ (Kernel.lines_correspond _ Lift) s off PC)
      as [t [X [[G [_ [Z [_ Mem]]]] [P Out]]]].
    exists t. split; [exact X|]. split; [exact P|].
    split; [intro g;unfold reg;rewrite G;apply R|]. split; [intros b H;rewrite Z;apply F,H|]. split.
    + intros j z J. rewrite Out. cbn [effects fold_left apply_effect Blocks.zmm]. rewrite Ops. apply Kernel.run_reads.
      * intros b delta I. apply (kernel_operand loc l c d s ops b delta j R Addrs Read J V Refs I).
      * intros r; apply L; exact J.
    + intro x. unfold byte. rewrite Mem;apply Bytes.
  - (* VZEROUPPER. *)
    injection E as <- <-. eexists; split; [apply one; [exact PC|reflexivity]|]. split.
    + rewrite rip_with_pc. unfold BlockWalk.bytes. cbn [code op_instrs map fold_right line fst]. now rewrite Z.add_0_r.
    + split; [exact R|]. split; [exact F|]. split; [|exact Bytes].
      intros j z J. change (w64 (if (z <? 16)%nat && (2 <=? j)%nat then 0 else vecs s z j) =
        if (z <? 16)%nat && (2 <=? j)%nat then 0 else Blocks.zmm d j z).
      destruct (_ && _)%bool; [reflexivity|apply L;exact J].
Qed.
