(* Register-only masked blocks, including immediate moves, arithmetic and blend.
   The lane evaluator represents eight vector lanes and all 64 bits of each
   architectural opmask. Qword comparisons clear every bit above lane 7. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.regions.WordBounds sym.regions.MemoryGeometry.
From Machine Require sym.masks.MaskedWords sym.packing.Packed sym.cursors.LinkedCalls.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics Reads RoundTrip Program Memory.
From Machine Require Import sym.cursors.Related sym.cursors.VectorSim.
Import ListNotations. Local Open Scope Z_scope.
Module W := MaskedWords.

Definition advance slide read next i (vs:nat->W.lane) j :=
  W.step j (fun t=>read (w64 (slide+t))) next (vs j) i.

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
  (forall a,byte t a=byte c a) /\ zf t=zf c /\ cf t=cf c /\
  forall g,g<>RAX -> reg t g=reg c g.

Lemma pc_agrees c vs x : agrees c vs -> agrees (with_pc c x) vs.
Proof. destruct 1;constructor;assumption. Qed.

Ltac compute_lane :=
  unfold advance; cbn [W.step W.step_for_bit W.mask W.zmm W.rax W.Compare W.cmp_instr W.Union W.Xor W.MoveImm W.Splat W.Add W.Blend].
Ltac other_register :=
  intros ? r N; compute_lane; unfold Packed.update; rewrite (proj2 (Nat.eqb_neq _ _) N);reflexivity.
Ltac destination :=
  unfold Packed.update;rewrite Nat.eqb_refl.
Ltac begin_op :=
  eexists;split;[reflexivity|split;[reflexivity|split;
    [unfold registers_only;repeat split;try reflexivity;intros;apply reg_set_reg_other;congruence|]]];
  apply pc_agrees.

(* One instruction that ends at [next]. *)
Lemma operation slide next i pol c vs read :
  W.valid i = true -> (forall a,load 8 c a=read a) -> agrees c vs ->
  exists t, exec pol i (slide+next) c=Some t /\ rip t=w64 (slide+next) /\
    registers_only c t /\ agrees t (advance slide read next i vs).
Proof.
  intros Valid Read A. destruct A as [V K Acc].
  assert (A:agrees c vs) by (constructor;assumption).
  destruct (W.valid_source i next Valid) as (f & Src & <-).
  destruct Src as [p d g a rhs|d a b|d a b|wide x|d|d g a b|d g a b].
  - destruct rhs as [b|target].
    + destruct p; (begin_op; eapply mask_update;[exact A| |other_register|reflexivity|reflexivity]);
        intros j J;compute_lane;destination;
        (destruct (Nat.ltb_spec j 8) as [L|L];[|reflexivity]);
        unfold enabled, Step.selected; cbn [vsrc_value]; rewrite (K _ _ J), !(V _ _ L);reflexivity.
    + assert (EA : slide+next+(-next+target)=slide+target) by ring.
      destruct p; (begin_op; eapply mask_update;[exact A| |other_register|reflexivity|reflexivity]);
        intros j J;compute_lane;destination;
        (destruct (Nat.ltb_spec j 8) as [L|L];[|reflexivity]);
        unfold enabled, Step.selected; rewrite (K _ _ J),(V _ _ L);
        cbn [vsrc_value ea];rewrite EA,W.resolved,<-Read;reflexivity.
  - begin_op. eapply mask_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    now rewrite !(K _ _ J).
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    rewrite masked0. cbn [vbin_lane vsrc_value].
    rewrite w64_small by (apply xor_word;apply w64_range). now rewrite !(V _ _ J).
  - apply W.valid_core in Valid.
    destruct wide; begin_op;constructor;try assumption;intro j;rewrite reg_set_reg_same;
      compute_lane;cbn [W.MoveImm valid] in Valid;
      apply andb_true_iff in Valid as [Lo Hi];apply Z.leb_le in Lo;apply Z.ltb_lt in Hi;
      unfold trunc,w64;rewrite (Z.mod_small x) by lia;apply Z.mod_small;lia.
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    rewrite w64_small by apply reg_range. apply Acc.
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    unfold masked,enabled, Step.selected. rewrite (K g j ltac:(lia)).
    destruct ((g=?0)%nat || W.mask (vs j) g)%bool.
    + cbn [vbin_lane vsrc_value]. unfold Bits.vpaddq. rewrite w64_idem,!(V _ _ J).
      reflexivity.
    + cbn. rewrite lane_canonical. apply V,J.
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    unfold enabled, Step.selected. rewrite (K g j ltac:(lia)).
    destruct ((g=?0)%nat || W.mask (vs j) g)%bool;rewrite lane_canonical;apply V,J.
Qed.

Definition lanes_after slide read pc ops vs j :=
  W.run j (fun t => read (w64 (slide+t))) pc ops (vs j).

Lemma block slide pol ops : forall pc bytes c vs read,
  W.assemble ops = Some bytes -> loaded c (slide+pc) bytes ->
  fits64 (slide+pc) (Z.of_nat (length bytes)) -> rip c=w64 (slide+pc) ->
  (forall a,load 8 c a=read a) -> agrees c vs ->
  exists t, run pol (length ops) c=Some t /\ registers_only c t /\
    rip t=w64 (slide+pc+Z.of_nat(length bytes)) /\ agrees t (lanes_after slide read pc ops vs).
Proof.
 induction ops as [|i ops IH];intros pc bytes c vs read Asm Map [Lo Hi] IP Read A.
 - injection Asm as <-;exists c;split;[reflexivity|split;[unfold registers_only;repeat split;reflexivity|]].
   split;[cbn [length Z.of_nat];now rewrite Z.add_0_r|exact A].
 - destruct (W.assemble_cons _ _ _ Asm) as (Valid & tail & Rest & ->).
   pose proof (W.valid_core _ Valid) as Core;pose proof (proj1 (encode_length _ Core)) as Len.
   rewrite length_app,Nat2Z.inj_add in Hi.
   destruct (operation slide (pc+W.size i) i pol c vs read Valid Read A) as (u & Exec & At & [Mem [ZF [CF G]]] & U).
   assert (One:step pol c=Some u).
   { rewrite (step_encoded pol c _ i tail Core Map ltac:(rewrite IP;apply w64_small;lia)).
     rewrite <-Z.add_assoc;exact Exec. }
   assert (Map':loaded u (slide+(pc+W.size i)) tail).
   { intros j J;rewrite Mem;unfold W.size;rewrite Z.add_assoc;exact (loaded_suffix _ _ _ _ Map j J). }
   assert (Read':forall a,load 8 u a=read a).
   { intro a;rewrite <-Read;apply Memory.load_ext;intros;apply Mem. }
   destruct (IH (pc+W.size i) tail u _ read Rest Map' ltac:(unfold W.size;split;lia) At Read' U)
     as (t & Run & [Mem' [ZF' [CF' G']]] & End & Final).
   exists t;split;[cbn [run length];now rewrite One|split;[|split;[|exact Final]]].
   + unfold registers_only;rewrite ZF',CF',ZF,CF;repeat split;intros;[now rewrite Mem',Mem|now rewrite G',G].
   + rewrite End,length_app,Nat2Z.inj_add;unfold W.size;f_equal;ring.
Qed.

(* From the legacy caller's actual CPU, incoming mask bank and mapped code
   to every vector lane, all 64 bits of each opmask and RAX after the block. *)
Theorem execute_sim slide pc ops bytes s carry ks c pol :
  W.assemble ops=Some bytes -> loaded c (slide+pc) bytes ->
  fits64 (slide+pc) (Z.of_nat(length bytes)) -> rip c=w64 (slide+pc) ->
  LinkedCalls.well_formed s -> related s carry ks c ->
  exists t, run pol (length ops) c=Some t /\ registers_only c t /\
    rip t=w64 (slide+pc+Z.of_nat(length bytes)) /\ agrees t (W.execute pc ops slide s (fun j r=>ks r j)).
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
