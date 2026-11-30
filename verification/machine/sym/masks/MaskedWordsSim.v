(* Register-only masked blocks, including immediate moves, arithmetic and blend.
   The lane evaluator represents eight vector lanes and all 64 bits of each
   architectural opmask. Qword comparisons clear every bit above lane 7. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.regions.WordBounds sym.regions.MemoryGeometry.
From Machine Require sym.masks.MaskedWords sym.packing.Packed sym.assembly.ProgramLayout sym.cursors.LinkedCalls.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics Reads RoundTrip Program Memory.
From Machine.core.theory Require LocatedBlock.
From Machine Require Import sym.cursors.Related sym.cursors.VectorSim.
Import ListNotations. Local Open Scope Z_scope.
Module W := MaskedWords.

Definition instruction pc op :=
  match op with
  | W.Compare p d g a rhs => W.cmp_instr p d g a
      (match rhs with W.Reg b=>VReg b | W.Rip x=>VBcst (RipRel (W.relative pc x (W.cmp_bytes p d g a rhs))) end)
  | W.Union d a b => KBIN KOR d a b
  | W.Xor d a b => VBIN VPXORQ d 0 false a (VReg b)
  | W.MoveImm wide x => if wide then MOVri64 RAX x else MOVri32 RAX x
  | W.Splat d => VPBROADCASTQr d RAX
  | W.Add d k a b => VBIN VPADDQ d k false a (VReg b)
  | W.Blend d k a b => VPBLENDMQ d k a b
  end.

Lemma encoding pc op : W.encode pc op = encode (instruction pc op).
Proof.
  destruct op as [p d g a [b|x]| | |[] x| | |]; try reflexivity;
    cbn [W.encode Packed.encode Packed.core_of ProgramLayout.op_instrs flat_map instruction];
    apply app_nil_r.
Qed.

Lemma cmp_len pred d g a x : length (encode (W.cmp_instr pred d g a (VBcst (RipRel x)))) =
  length (encode (W.cmp_instr pred d g a (VBcst (RipRel 0)))).
Proof. destruct pred;reflexivity. Qed.

Lemma encodable pc op : W.valid pc op = true -> valid (instruction pc op) = true.
Proof.
 destruct op as [p d g a [b|x]|d a b|d a b|[] x|d|d g a b|d g a b];try destruct p;
 unfold W.valid,instruction;cbn [W.cmp_instr valid valid_vsrc valid_addr zmm_ok k_ok];
 repeat rewrite andb_true_iff;tauto.
Qed.

Definition advance slide read op (vs:nat->W.lane) j :=
  W.step j (fun t=>read (w64 (slide+t))) (vs j) op.

Record agrees (c:state) (vs:nat->W.lane) : Prop := {
  vector_value : forall r j, (j<8)%nat -> lane c r j = W.zmm (vs j) r;
  mask_value : forall k j, (j<64)%nat -> kbit c k j = W.mask (vs j) k;
  acc_value : forall j, reg c RAX = W.rax (vs j)
}.

Lemma lane_canonical c r j : w64 (lane c r j) = lane c r j.
Proof. apply w64_idem. Qed.

(* Register destinations are updated simultaneously in every represented lane. *)
Lemma vector_update c vs d f ys :
  agrees c vs ->
  (forall j, (j<8)%nat -> w64 (f j) = W.zmm (ys j) d) ->
  (forall j r, r<>d -> W.zmm (ys j) r=W.zmm (vs j) r) ->
  (forall j k, W.mask (ys j) k=W.mask (vs j) k) ->
  (forall j, W.rax (ys j)=W.rax (vs j)) -> agrees (set_vec c d f) ys.
Proof.
  intros [V K A] D Other Masks Acc. constructor.
  - intros r j J. rewrite lane_set_vec. destruct (Nat.eqb_spec r d) as [->|N].
    + apply D,J.
    + rewrite Other by exact N. apply V,J.
  - intros. rewrite kbit_set_vec,Masks. apply K;assumption.
  - intro j. rewrite reg_set_vec,Acc. apply A.
Qed.

Lemma mask_update c vs d f ys :
  agrees c vs ->
  (forall j, (j<64)%nat -> f j=W.mask (ys j) d) ->
  (forall j k, k<>d -> W.mask (ys j) k=W.mask (vs j) k) ->
  (forall j r, W.zmm (ys j) r=W.zmm (vs j) r) ->
  (forall j, W.rax (ys j)=W.rax (vs j)) -> agrees (set_mask c d f) ys.
Proof.
  intros [V K A] D Other Vectors Acc. constructor.
  - intros. rewrite lane_set_mask,Vectors. apply V;assumption.
  - intros k j J. rewrite kbit_set_mask. destruct (Nat.eqb_spec k d) as [->|N].
    + rewrite (proj2 (Nat.ltb_lt j 64) ltac:(lia)). exact (D j J).
    + rewrite Other by exact N. apply K,J.
  - intro j. rewrite reg_set_mask,Acc. apply A.
Qed.

Definition registers_only c t :=
  State.mem t=State.mem c /\ zf t=zf c /\ cf t=cf c /\
  forall g,g<>RAX -> reg t g=reg c g.

Lemma pc_agrees c vs x : agrees c vs -> agrees (with_pc c x) vs.
Proof. destruct 1;constructor;assumption. Qed.

Ltac other_register :=
  intros ? r N; unfold advance; cbn [W.step W.step_for_bit W.mask W.zmm]; unfold Packed.update; rewrite (proj2 (Nat.eqb_neq _ _) N);reflexivity.
Ltac destination :=
  unfold Packed.update;rewrite Nat.eqb_refl.
Ltac begin_op :=
  eexists;split;[reflexivity|split;[reflexivity|split;
    [unfold registers_only;repeat split;try reflexivity;intros;apply reg_set_reg_other;congruence|]]];
  apply pc_agrees.

Lemma operation slide pc op pol c vs :
  W.valid pc op = true -> agrees c vs ->
  let next := slide+(pc+Z.of_nat(length(W.encode pc op))) in
  exists t, exec pol (instruction pc op) next c=Some t /\ State.pc t=next /\
    registers_only c t /\ agrees t (advance slide (load 8 c) op vs).
Proof.
  intros Valid A next. destruct A as [V K Acc].
  assert (A:agrees c vs) by (constructor;assumption).
  destruct op as [p d g a rhs|d a b|d a b|wide x|d|d g a b|d g a b].
  - destruct rhs as [b|target].
    + destruct p; (begin_op; eapply mask_update;[exact A| |other_register|reflexivity|reflexivity]);
        intros j J;unfold advance;cbn [W.step W.step_for_bit W.mask];destination;
        (destruct (Nat.ltb_spec j 8) as [L|L];[|reflexivity]);
        unfold enabled; cbn [vsrc_value]; rewrite (K _ _ J), !(V _ _ L);reflexivity.
    + assert (EA : next+W.relative pc target (W.cmp_bytes p d g a (W.Rip target))=slide+target).
      { unfold next,W.encode,W.relative,W.cmp_bytes. rewrite cmp_len. ring. }
      destruct p; (begin_op; eapply mask_update;[exact A| |other_register|reflexivity|reflexivity]);
        intros j J;unfold advance;cbn [W.step W.step_for_bit W.mask];destination;
        (destruct (Nat.ltb_spec j 8) as [L|L];[|reflexivity]);
        unfold enabled; rewrite (K _ _ J),(V _ _ L);
        cbn [vsrc_value ea];rewrite EA;reflexivity.
  - begin_op. eapply mask_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;unfold advance;cbn [W.step W.step_for_bit W.mask];destination.
    now rewrite !(K _ _ J).
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;unfold advance;cbn [W.step W.step_for_bit W.zmm];destination.
    rewrite masked0. cbn [vbin_lane vsrc_value].
    rewrite w64_small by (apply xor_word;apply w64_range). now rewrite !(V _ _ J).
  - destruct wide; begin_op;constructor;try assumption;intro j;rewrite reg_set_reg_same;
      cbn [advance W.step W.step_for_bit W.rax];cbn [W.valid Packed.valid Packed.valid_with_alignment] in Valid;
      apply andb_true_iff in Valid as [Lo Hi];apply Z.leb_le in Lo;apply Z.ltb_lt in Hi;
      unfold trunc,w64;rewrite (Z.mod_small x) by lia;apply Z.mod_small;lia.
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;unfold advance;cbn [W.step W.step_for_bit W.zmm];destination.
    rewrite w64_small by apply reg_range. apply Acc.
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;unfold advance;cbn [W.step W.step_for_bit W.zmm];destination.
    unfold masked,enabled. rewrite (K g j ltac:(lia)).
    destruct ((g=?0)%nat || W.mask (vs j) g)%bool.
    + cbn [vbin_lane vsrc_value]. rewrite w64_idem,!(V _ _ J).
      unfold Bits.vpaddq. symmetry;apply low64_w64.
    + cbn. rewrite lane_canonical. apply V,J.
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;unfold advance;cbn [W.step W.step_for_bit W.zmm];destination.
    unfold enabled. rewrite (K g j ltac:(lia)).
    destruct ((g=?0)%nat || W.mask (vs j) g)%bool;rewrite lane_canonical;apply V,J.
Qed.

Definition lanes_after slide read ops vs j :=
  fold_left (W.step j (fun t => read (w64 (slide+t)))) ops (vs j).

Lemma fold_lanes slide read ops : forall vs j,
  fold_left (fun m op=>advance slide read op m) ops vs j=lanes_after slide read ops vs j.
Proof.
 induction ops as [|op rest IH];intros vs j;[reflexivity|].
 cbn [fold_left];rewrite IH;reflexivity.
Qed.

Lemma agrees_lanes c f g : (forall j,f j=g j) -> agrees c f -> agrees c g.
Proof. intros E [V K A];constructor;intros;rewrite <-E;auto. Qed.

Lemma block slide pol ops : forall pc bytes c vs read,
  W.assemble pc ops = Some bytes -> loaded c (slide+pc) bytes ->
  fits64 (slide+pc) (Z.of_nat (length bytes)) -> rip c=w64 (slide+pc) ->
  (forall a,load 8 c a=read a) -> agrees c vs ->
  exists t, run pol (length ops) c=Some t /\ registers_only c t /\
    rip t=w64 (slide+pc+Z.of_nat(length bytes)) /\ agrees t (lanes_after slide read ops vs).
Proof.
 intros base bytes c vs read Asm Map [Lo Hi] IP Read A.
 set (next:=fun m op=>advance slide read op m).
 set (eval:=fun ops m out=>fold_left next ops m=out).
 set (tracks:=fun m u=>registers_only c u /\ agrees u m).
 assert (Run:exists t,run pol (length ops) c=Some t /\ tracks (fold_left next ops vs) t /\
     rip t=w64(slide+base+Z.of_nat(length bytes))).
 { unshelve eapply (LocatedBlock.run_block W.valid W.encode eval (fun op m out=>out=next m op)
     tracks pol slide _ _ _ ops base bytes vs _ c Asm eq_refl);try assumption.
   - intros m out E;exact E.
   - intros op xs m out E;exists (next m op);auto.
   - intros loc op m mid start Good -> [[Mem [ZF [CF G]]] Track].
     destruct (operation slide loc op pol start m Good Track) as [u [Exec [At [[Mem' [ZF' [CF' G']]] U]]]].
     exists (instruction loc op),u;split;[apply encodable,Good|split;[symmetry;apply encoding|]].
     split;[exact Exec|split;[exact At|split;[intro a;unfold byte;now rewrite Mem'|]]].
     split.
     + unfold registers_only;rewrite Mem',ZF',CF',Mem,ZF,CF;repeat split;intros;now rewrite G',G.
     + eapply agrees_lanes;[|exact U]. intro j;unfold next,advance.
       destruct op as [p d g a [b|addr]| | | | | |];cbn [W.step W.step_for_bit];try reflexivity.
       rewrite <-Read. assert (E:load 8 start (w64(slide+addr))=load 8 c (w64(slide+addr))).
       { apply Memory.load_ext;intros;unfold byte;now rewrite Mem. }
       now rewrite E.
   - split;[unfold registers_only;repeat split;reflexivity|exact A]. }
 destruct Run as [t [Run [[Kept End] At]]];exists t;split;[exact Run|split;[exact Kept|split;[exact At|]]].
 eapply agrees_lanes;[apply fold_lanes|exact End].
Qed.

(* From the legacy caller's actual CPU, incoming mask bank and mapped code
   to every vector lane, all 64 bits of each opmask and RAX after the block. *)
Theorem execute_sim slide pc ops bytes s carry ks c pol :
  W.assemble pc ops=Some bytes -> loaded c (slide+pc) bytes ->
  fits64 (slide+pc) (Z.of_nat(length bytes)) -> rip c=w64 (slide+pc) ->
  LinkedCalls.well_formed s -> related s carry ks c ->
  exists t, run pol (length ops) c=Some t /\ registers_only c t /\
    rip t=w64 (slide+pc+Z.of_nat(length bytes)) /\ agrees t (W.execute ops slide s (fun j r=>ks r j)).
Proof.
  intros Asm M Fit PC Wf R. apply (block slide pol ops pc bytes c
    (fun j=>W.Lane (LinkedCalls.vectors s j) (fun k=>ks k j) (LinkedCalls.regs s 0%nat))
    (ByteRanges.read_word (LinkedCalls.mem s)) Asm M Fit PC).
  - apply rd_word with (carry:=carry) (ks:=ks);assumption.
  - constructor.
    + intros; eapply rd_vec;eassumption.
    + intros k j J;apply (rd_k _ _ _ _ _ _ R);lia.
    + intro j. exact (rd_reg _ _ _ _ Wf R RAX).
Qed.
