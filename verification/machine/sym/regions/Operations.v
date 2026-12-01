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
Definition keeps_masks i := forall pol next s t,exec pol i next s=Some t -> forall k j,kbit t k j=kbit s k j.
Lemma fragment_masks i : encodable i=true -> keeps_masks i.
Proof.
 intro E;destruct (encodable_shape i E);try destruct high;intros pol next s t;
 cbn [exec Instructions.madd];intros [= <-];reflexivity.
Qed.

Lemma operation_masks p op : valid_op p op=true -> Forall keeps_masks (op_instrs p op).
Proof.
 intro V;destruct op as [i|fragment];cbn [op_instrs].
 - constructor;[|constructor]. destruct (valid_scalar_shape i V) as [| | |[]| | | | | | | | | |];
   intros pol next u t;try (cbn [exec alu_result writes_result];intros [= <-];reflexivity).
   cbn [exec];unfold store;destruct (permitted _ _ _);[intros [= <-];reflexivity|discriminate].
 - apply Forall_forall;intros k I;cbn [valid_op] in V;unfold fragment_code in I.
   destruct (lookup_fragment p fragment);[|discriminate].
   exact (fragment_masks _ (proj1 (forallb_forall _ _) V _ I)).
Qed.

Lemma execute_masks pol slide o ops s t : Forall keeps_masks ops ->
 execute pol slide o (map line ops) s=Some t -> forall k j,kbit t k j=kbit s k j.
Proof.
 intros All;revert o s t;induction All as [|i ops Keep Tail IH];intros o s t.
 - intros [= <-];reflexivity.
 - cbn [map line execute];destruct (rip s=?w64(slide+o));[|discriminate].
   destruct (exec pol i _ s) as [u|] eqn:One;[|discriminate].
   intros Rest k j;rewrite (IH _ _ _ Rest);exact (Keep _ _ _ _ One k j).
Qed.

Definition matches loc c d flat s :=
  registers loc (Blocks.gpr c) s /\ flags c s /\ lanes d s /\ forall x, byte s x = flat x.

Lemma integer loc c s g n : registers loc (Blocks.gpr c) s -> gpr_words (Blocks.gpr c) ->
  Blocks.gpr c (gn g) = Int n -> reg s g = n.
Proof.
  intros R W E. specialize (R g). rewrite E in R.
  specialize (W (gn g)). rewrite E in W. rewrite R. exact (w64_small _ W).
Qed.

(* The forms that produce a vector effect are handled one by one. *)
Definition scalar_op i := match i with
  | VPBROADCASTQr _ _ | VMOV _ _ _ _ _ | VMOVstore _ _ _ _ | VZEROUPPER => false | _ => true end.
Definition aligns op := match op with Plain (ALUri And W64 RSP _ _) => true | _ => false end.
Definition alignment loc c op := aligns op = true ->
  forall r d, Blocks.gpr c 4%nat = Ptr (r,d) -> origin loc r mod 64 = 0.


Lemma aligned origin d : origin mod 64 = 0 ->
  w64 (Z.land (w64 (origin+d)) (-64)) = w64 (origin+(d-d mod 64)).
Proof.
  intro Al. rewrite <- (aligned_region_and _ d Al). unfold w64.
  rewrite <- !ScalarSim.land_mod by lia. now rewrite Z.mod_mod by lia.
Qed.

Lemma scalar_step l loc c mid es s next pol i :
  scalar_op i = true -> valid_instr i = true ->
  registers loc (Blocks.gpr c) s -> flags c s -> gpr_words (Blocks.gpr c) -> alignment loc c (Plain i) ->
  exec_instr l c i = Some (mid,es) ->
  es = [] /\ exists t, exec pol i next s = Some t /\ rip t = w64 next /\
    registers loc (Blocks.gpr mid) t /\ flags mid t /\
    (forall z j, lane t z j = lane s z j) /\ (forall a, byte t a = byte s a) /\ forall k j, kbit t k j = kbit s k j.
Proof.
  intros Kind V R F Words Al E. pose proof (valid_scalar_shape i V) as S.
  destruct S as [dst imm|imm|dst|[|] imm|dst base disp|dst|dst base disp|src base disp| |dst src| |imm|r mask|r imm];
    try discriminate; cbn [exec_instr] in E.
  all: repeat match type of E with context [match ?x with _ => _ end] => destruct x eqn:? end;
    try discriminate; injection E as <- <-; split; [reflexivity|].
  all: eexists; split; [reflexivity|]; split; [reflexivity|].
  all: cbn [Blocks.gpr Blocks.zf set_gpr]; split.
  all: try solve [split; [exact F|repeat split; reflexivity]].
  all: try solve [split; [intros ? H; discriminate|repeat split; reflexivity]].
  - apply (set_register _ _ _ dst); [exact R|reflexivity].
  - apply (set_register _ _ _ RAX); [exact R|reflexivity].
  - apply (set_register _ _ _ RSP); [exact R|].
    cbn [represents]. match goal with A : pointer_at c _ _ = Some _ |- _ =>
      pose proof (pointer_value _ _ _ RSP _ _ R A) as Ptr end.
    change (w64 (w64 ((reg s RSP mod 2^64) - (imm mod 2^64))) = w64 (address_of loc p)).
    rewrite w64_idem. unfold w64. rewrite <-Zminus_mod.
    replace (reg s RSP - imm) with (reg s RSP + -imm) by ring. exact Ptr.
  - apply (set_register _ _ _ RSP); [exact R|].
    change (w64 (w64 ((reg s RSP mod 2^64) + (imm mod 2^64))) = w64 (address_of loc p)).
    rewrite w64_idem. unfold w64. rewrite <-Zplus_mod.
    exact (pointer_value _ _ _ RSP _ _ R ltac:(eassumption)).
  - apply (set_register _ _ _ dst); [exact R|]. cbn [represents].
    unfold ea; rewrite w64_idem,Z.add_0_r.
    exact (pointer_value _ _ _ base _ _ R ltac:(eassumption)).
  - apply (set_register _ _ _ dst); [exact R|].
    now rewrite (integer _ _ _ dst bits R Words ltac:(eassumption)).
  - split; [|repeat split; reflexivity]. intros b [= <-].
    change (Some (trunc 32 (reg s dst-1) =? 0) = Some (trunc 32 (bits-1) =? 0)).
    now rewrite (integer _ _ _ dst bits R Words ltac:(eassumption)).
  - apply (set_register _ _ _ dst); [exact R|].
    change (represents loc (Blocks.gpr c (gn src)) (w64 (w64 (reg s src)))).
    rewrite w64_idem,w64_small by apply w64_range. exact (R src).
  - apply (set_register _ _ _ RSP); [exact R|].
    unfold pointer_at in Heqo. destruct (Blocks.gpr c 4%nat) as [|[r i]|] eqn:G; try discriminate.
    injection Heqo as <- <-. specialize (Al eq_refl r i G). specialize (R RSP).
    change (represents loc (Blocks.gpr c 4%nat) (reg s RSP)) in R.
    rewrite G in R. change (reg s RSP = w64 (origin loc r+i)) in R.
    change (w64 (w64 (Z.land (reg s RSP) (-64))) = w64 (origin loc r+(i+0-(i+0) mod 64))).
    rewrite w64_idem,R,Z.add_0_r. now apply aligned.
  - apply (set_register _ _ _ RAX); [exact R|reflexivity].
  - exact R.
  - split; [|repeat split; reflexivity]. intros b [= <-].
    cbn [valid_instr] in V; apply andb_true_iff in V as [_ V].
    unfold unsigned in V; apply andb_true_iff in V as [Lo Hi]; apply Z.leb_le in Lo; apply Z.ltb_lt in Hi.
    change (Some (trunc 32 (Z.land (reg s r) mask) =? 0) = Some (Z.land (bits mod 2^32) mask =? 0)).
    rewrite (integer _ _ _ r bits R Words ltac:(eassumption)). unfold trunc. rewrite <-ScalarSim.land_mod by lia.
    now rewrite (Z.mod_small mask) by lia.
  - exact R.
  - split; [|repeat split; reflexivity]. intros b [= <-].
    change (Some (((reg s r mod 2^32 - imm mod 2^32) mod 2^32) =? 0) =
      Some (bits mod 2^32 =? imm mod 2^32)).
    rewrite (integer _ _ _ r bits R Words ltac:(eassumption)),ScalarSim.sub_zero;
      [reflexivity|apply Z.mod_pos_bound;lia|apply Z.mod_pos_bound;lia].
Qed.

Lemma line_instrs ops : map snd (map line ops) = ops.
Proof. induction ops; cbn [map line snd]; congruence. Qed.

Definition stores loc pol es := forall r a, In (Blocks.Write r a) es -> permitted pol (address_of loc a) 64 = true.

Definition saved p loc es d flat := replay p loc (map DataOp es) d flat.

Lemma one pol base off s i t : rip s = w64 (base + off) ->
  exec pol i (base + off + Z.of_nat (length (encode i))) s = Some t ->
  BlockWalk.execute pol base off [line i] s = Some t.
Proof. intros P E. cbn [BlockWalk.execute line]. now rewrite P,Z.eqb_refl,E. Qed.

Lemma operation p l loc c d flat s off op mid es pol :
  valid_op p op = true -> gpr_words (Blocks.gpr c) ->
  matches loc c d flat s -> rip s = w64 (code_base loc + off) ->
  addresses loc l -> reads loc l d s -> alignment loc c op ->
  exec_op p l c op = Some (mid,es) -> stores loc pol es ->
  let lines := code p op in
  exists t, BlockWalk.execute pol (code_base loc) off lines s = Some t /\
    rip t = w64 (code_base loc + off + BlockWalk.bytes lines) /\
    matches loc mid (effects p es d) (saved p loc es d flat) t.
Proof.
  intros V W [R [F [L Bytes]]] PC Addrs Read Al E Perm. cbn zeta.
  destruct op as [i|fragment]; cbn [valid_op exec_op] in V,E; [destruct (scalar_op i) eqn:Kind|].
  { unfold code. cbn [op_instrs map].
    destruct (scalar_step l loc c mid es s (code_base loc+off+Z.of_nat (length (encode i)))
      pol i Kind V R F W Al E) as [-> [t [X [P [G [Z [Vec [Mem _]]]]]]]].
    exists t. split; [now apply one|]. split; [rewrite P; unfold BlockWalk.bytes; cbn [fold_right line fst]; now rewrite Z.add_0_r|].
    split; [exact G|]. split; [exact Z|]. split.
    - intros j z J. rewrite Vec. apply L; exact J.
    - intro x. rewrite Mem. apply Bytes. }
  { pose proof (valid_scalar_shape i V) as S.
    destruct S as [| |dst| | | |dst base disp|src base disp| | | | | |]; try discriminate; cbn [exec_instr] in E.
  - (* Broadcast RAX into a vector. *)
    destruct (Blocks.gpr c 0%nat) as [n| |] eqn:G; try discriminate.
    injection E as <- <-. pose proof (integer _ _ _ RAX n R W G) as N.
    eexists. split; [apply one; [exact PC|reflexivity]|]. split.
    + rewrite rip_with_pc. unfold BlockWalk.bytes. cbn [code op_instrs map fold_right line fst]. now rewrite Z.add_0_r.
    + split; [exact R|]. split; [exact F|]. split; [|exact Bytes].
      intros j z J. rewrite lane_with_pc,lane_set_vec. cbn [effects fold_left apply_effect register_write Blocks.zmm].
      unfold put. rewrite Nat.eqb_sym. destruct (dst =? z)%nat; [now rewrite w64_small by apply w64_range|apply L;exact J].
  - (* An unaligned vector load. *)
    destruct (pointer_at c _ _) as [a|] eqn:A; [|discriminate].
    destruct (vector_ok l a false) eqn:Ok; [|discriminate]. injection E as <- <-.
    destruct (load_row loc c d s dst base disp a pol
      (code_base loc+off+Z.of_nat (length (encode (VMOV false dst 0 false (VMem (Mem base None disp))))))
      R L A (Addrs _ _ Ok) (fun j J => Read a j Ok J))
      as [t [X [P [[G [_ [Z [_ Mem]]]] Lt]]]].
    exists t. split; [apply one;assumption|]. split.
    + rewrite P. unfold BlockWalk.bytes. cbn [code op_instrs map fold_right line fst]. now rewrite Z.add_0_r.
    + split; [intro g; rewrite G;apply R|]. split; [intros b H;rewrite Z;apply F,H|].
      split; [exact Lt|]. intro x. rewrite Mem. apply Bytes.
  - (* An unaligned vector store. *)
    destruct (pointer_at c _ _) as [a|] eqn:A; [|discriminate].
    destruct (vector_ok l a true) eqn:Ok; [|discriminate]. injection E as <- <-.
    destruct (store_row loc c d s src base disp a pol
      (code_base loc+off+Z.of_nat (length (encode (VMOVstore false (Mem base None disp) 0 src))))
      R L A (Addrs _ _ Ok) (Perm src a (or_introl eq_refl)))
      as [t [X [P [G [Z [Vec [_ [_ Mem]]]]]]]].
    exists t. split; [apply one;assumption|]. split.
    + rewrite P. unfold BlockWalk.bytes. cbn [code op_instrs map fold_right line fst]. now rewrite Z.add_0_r.
    + split; [intro g;rewrite G;apply R|]. split; [intros b H;rewrite Z;apply F,H|]. split.
      * intros j z J;rewrite Vec;apply L,J.
      * intro x. rewrite Mem. unfold saved. cbn [map replay write_event]. unfold write_bytes.
        destruct (_ && _)%bool; [reflexivity|apply Bytes].
  - (* VZEROUPPER. *)
    injection E as <- <-. eexists; split; [apply one; [exact PC|reflexivity]|]. split.
    + rewrite rip_with_pc. unfold BlockWalk.bytes. cbn [code op_instrs map fold_right line fst]. now rewrite Z.add_0_r.
    + split; [exact R|]. split; [exact F|]. split; [|exact Bytes].
      intros j z J. change (w64 (if (z <? 16)%nat && (2 <=? j)%nat then 0 else vecs s z j) =
        if (z <? 16)%nat && (2 <=? j)%nat then 0 else Blocks.zmm d j z).
      destruct (_ && _)%bool; [reflexivity|apply L;exact J]. }
  (* Arithmetic with captured base registers. *)
  destruct (lookup_fragment p fragment) as [ops|] eqn:Find; [|discriminate].
  destruct (forallb _ (load_operands ops)) eqn:Refs; [|discriminate]. injection E as <- <-.
  assert (Ops : fragment_code p fragment = ops) by (unfold fragment_code;now rewrite Find).
  unfold code. cbn [op_instrs]. rewrite Ops.
  destruct (Kernel.execute_kernel pol (code_base loc) (map line ops) ltac:(now rewrite line_instrs) s off PC)
    as [t [X [[G [_ [Z [_ Mem]]]] [P Out]]]]. rewrite line_instrs in Out.
  exists t. split; [exact X|]. split; [exact P|].
  split; [intro g;rewrite G;apply R|]. split; [intros b H;rewrite Z;apply F,H|]. split.
  - intros j z J. rewrite Out. cbn [effects fold_left apply_effect Blocks.zmm]. rewrite Ops. apply Kernel.run_reads.
    + intros b delta I. apply (kernel_operand loc l c d s ops b delta j R Addrs Read J Refs I).
    + intros r; apply L; exact J.
  - intro x. rewrite Mem;apply Bytes.
Qed.
