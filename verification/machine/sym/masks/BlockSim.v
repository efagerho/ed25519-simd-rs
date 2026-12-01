(* The block interpreters for masked vectors and for predicates.

   [MaskedResult.execute] and [PredicateBlock.execute] compare memory at the
   instruction pointer with the core encoding of a list of instructions and
   then evaluate the list. The core decoder reads each encoding back, so
   each instruction is one step of the core machine. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Machine Require sym.cursors.ScalarBytes sym.cursors.MappedFetch
  sym.cursors.LinkedRun sym.masks.MaskTransfer sym.masks.MaskedWords sym.masks.MaskedResult
  sym.masks.PredicateBlock.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics RoundTrip Program.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.cursors.ScalarSim sym.cursors.VectorSim sym.cursors.FetchSim sym.masks.MaskSim.
From Machine Require sym.masks.MaskedWordsSim.
Import ListNotations.
Local Open Scope Z_scope.

Module MR := MaskedResult.
Module MW := MaskedWords.
Module PB := PredicateBlock.

Section Policy.
Variable pol : State.policy.

(* The interpreter's step on [i] is the core's execution of [i]. *)
Definition msim (next : Z) (i : instr) : Prop :=
  forall origin s carry ks c t kt,
  well_formed s -> related s carry ks c ->
  MR.step origin next s ks i = Some (t, kt) ->
  exists c', exec pol i (origin + next) c = Some c' /\
    related t carry kt c' /\ rip c' = w64 (origin + next).

Lemma mask_ext n (f g : nat -> bool) :
  (forall j, (j < n)%nat -> (j < 64)%nat -> g j = f j) ->
  forall j, (j <? 64)%nat && ((j <? n)%nat && g j) = (j <? 64)%nat && ((j <? n)%nat && f j).
Proof.
  intros E j. destruct (Nat.ltb_spec j 64); [|reflexivity].
  destruct (Nat.ltb_spec j n); [|reflexivity]. cbn [andb]. now apply E.
Qed.

Lemma word_of_bytes_read (f : nat -> Z) (m : Z -> Z) :
  (forall i, (i < 8)%nat -> f i = m (Z.of_nat i)) -> word_of_bytes f = read_word m 0.
Proof.
  intro E. unfold word_of_bytes, read_word. cbn [seq map le_value read_le].
  rewrite !E by lia. reflexivity.
Qed.

Ltac mbegin := intros origin s carry ks c t kt W R H; cbn [MR.step] in H.
Ltac mdone H :=
  injection H as <- <-; eexists; split; [reflexivity|split; [|reflexivity]]; apply wr_pc.
Ltac mmask R := unfold MR.set_mask; apply wr_mask; [|exact R]; apply mask_ext.
Ltac mvec R := unfold MR.merge, L.vector_dest; apply wr_vec; [|exact R].

(* Opmask instructions. *)
Lemma msim_invert next d a : msim next (KNOTW d a).
Proof. mbegin. mdone H. mmask R. intros j _ J. now rewrite (rd_k _ _ _ _ _ _ R J). Qed.
Lemma msim_xor next d a b : msim next (KBIN KXOR d a b).
Proof. mbegin. mdone H. mmask R. intros j _ J. cbv beta iota. now rewrite !(rd_k _ _ _ _ _ _ R J). Qed.
Lemma msim_xnor next d a b : msim next (KBIN KXNOR d a b).
Proof. mbegin. mdone H. mmask R. intros j _ J. cbv beta iota. now rewrite !(rd_k _ _ _ _ _ _ R J). Qed.
Lemma msim_and next d a b : msim next (KBIN KAND d a b).
Proof. mbegin. mdone H. mmask R. intros j _ J. cbv beta iota. now rewrite !(rd_k _ _ _ _ _ _ R J). Qed.
Lemma msim_fromgpr next k r : msim next (KMOVWkr k r).
Proof. mbegin. mdone H. mmask R. intros j _ _. now rewrite (rd_reg _ _ _ _ W R). Qed.

(* Tests that write an opmask. *)
Lemma msim_testbcst next k a rel :
  msim next (VPTESTMQ k a (VBcst (RipRel rel))).
Proof.
  mbegin. mdone H. mmask R. intros j J _. cbn [vsrc_value ea tuple].
  rewrite (rd_vec _ _ _ _ W R) by exact J. rewrite (rd_word _ _ _ _ W R).
  unfold word, w64. now rewrite Z.add_assoc.
Qed.
Lemma msim_testq next k a b : msim next (VPTESTMQ k a (VReg b)).
Proof.
  mbegin. mdone H. mmask R. intros j J _. cbn [vsrc_value].
  now rewrite !(rd_vec _ _ _ _ W R) by exact J.
Qed.
Lemma msim_testb next k a b : msim next (VPTESTMB k a b).
Proof.
  mbegin. mdone H. mmask R. intros j J _. cbv zeta.
  assert (Q : (j / 8 < 8)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  now rewrite !(rd_vec _ _ _ _ W R) by exact Q.
Qed.

(* Masked loads and arithmetic. *)
Ltac mmerge W R J :=
  unfold masked, enabled, Step.selected; rewrite (rd_k _ _ _ _ _ _ R) by lia;
  match goal with |- context [((?k =? 0)%nat || ?b)%bool] => destruct ((k =? 0)%nat || b)%bool end;
  [|now rewrite (rd_vec _ _ _ _ W R) by exact J].

Lemma msim_loadrow next d k b dd :
  msim next (VMOV true d k false (VMem (Mem b None dd))).
Proof.
  mbegin. unfold exec. cbn [tuple andb]. rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R).
  destruct (word (regs s (gn b) + disp_value 64 dd) mod 64 =? 0); [|discriminate].
  cbn [negb]. mdone H. mvec R. intros j J. mmerge W R J.
  now rewrite (rd_vload _ _ _ _ W R).
Qed.
Lemma msim_zerorow next d k b dd : (k =? 0)%nat = false ->
  msim next (VMOV false d k true (VMem (Mem b None dd))).
Proof.
  intro K. mbegin. unfold exec. cbn [tuple andb]. rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R).
  mdone H. mvec R. intros j J. unfold masked, enabled, Step.selected. rewrite K, (rd_k _ _ _ _ _ _ R) by lia.
  cbn [orb]. destruct (ks k j); [|reflexivity]. now rewrite (rd_vload _ _ _ _ W R).
Qed.
Lemma msim_sub next d k a b : msim next (VBIN VPSUBQ d k false a (VReg b)).
Proof.
  mbegin. mdone H. mvec R. intros j J. mmerge W R J.
  cbn [vbin_lane vsrc_value]. rewrite !(rd_vec _ _ _ _ W R) by exact J.
  unfold Bits.vpsubq. now rewrite w64_idem.
Qed.
Lemma msim_add next d k a b : msim next (VBIN VPADDQ d k false a (VReg b)).
Proof.
  mbegin. mdone H. mvec R. intros j J. mmerge W R J.
  cbn [vbin_lane vsrc_value]. rewrite !(rd_vec _ _ _ _ W R) by exact J.
  unfold Bits.vpaddq. now rewrite w64_idem.
Qed.
Lemma msim_gather next d k index disp :
  msim next (VPGATHERQQ d k index disp).
Proof.
  mbegin. mdone H. apply wr_mask; [reflexivity|]. mvec R. intros j J.
  mmerge W R J.
  now rewrite (rd_word _ _ _ _ W R), (rd_vec _ _ _ _ W R) by exact J.
Qed.

(* Unmasked vector results. *)
Lemma msim_bcast next d r : msim next (VPBROADCASTQr d r).
Proof. mbegin. mdone H. mvec R. intros j _. now rewrite (rd_reg _ _ _ _ W R). Qed.
Lemma msim_widenw next d rel : msim next (VPMOVZXWQ d (RipRel rel)).
Proof.
  mbegin. mdone H. mvec R. intros j _. cbn [ea]. rewrite (rd_load _ _ _ _ W R).
  unfold word, w64. now rewrite Z.add_assoc.
Qed.
Lemma msim_widenb next d b dd :
  msim next (VPMOVZXBQ d (Mem b None dd)).
Proof.
  mbegin. mdone H. mvec R. intros j _. cbn [tuple].
  now rewrite (rd_mem _ _ _ _ W R), (rd_ea_base _ _ _ _ _ _ _ _ W R).
Qed.
Lemma msim_maskbytes next d k : msim next (VPMOVM2B d k).
Proof.
  mbegin. mdone H. mvec R. intros j J. f_equal. unfold MR.mask_qword.
  apply word_of_bytes_read. intros i I. cbv beta.
  now rewrite Nat2Z.id, (rd_k _ _ _ _ _ _ R) by lia.
Qed.
Lemma msim_absbytes next d a : msim next (VPABSB d a).
Proof.
  mbegin. mdone H. mvec R. intros j J. f_equal. unfold MR.abs_qword.
  apply word_of_bytes_read. intros i I. cbv beta.
  now rewrite (rd_vec _ _ _ _ W R) by exact J.
Qed.
Lemma msim_lowq next d b dd :
  msim next (VMOVQload d (Mem b None dd)).
Proof.
  mbegin. mdone H. mvec R. intros j _. cbn [tuple]. destruct (j =? 0)%nat; [|reflexivity].
  now rewrite (rd_word _ _ _ _ W R), (rd_ea_base _ _ _ _ _ _ _ _ W R).
Qed.
Lemma msim_andn next d a b : msim next (VPANDNx d a b).
Proof.
  mbegin. mdone H. mvec R. intros j J. destruct (j <? 2)%nat; [|reflexivity].
  now rewrite !(rd_vec _ _ _ _ W R) by exact J.
Qed.

(* A valid instruction of the interpreter is the same step on the core. *)
Lemma valid_sim next i : MR.valid i = true -> msim next i.
Proof.
  intros V origin s carry ks c t kt W R H.
  pose proof (MR.step_shape _ _ _ _ _ _ H) as Form. revert origin s carry ks c t kt W R H.
  destruct Form;
  [apply msim_invert|apply msim_xor|apply msim_fromgpr|apply msim_testbcst|apply msim_loadrow|apply msim_sub
  |apply msim_bcast|apply msim_widenw|apply msim_add|apply msim_maskbytes|apply msim_absbytes|apply msim_widenb
  |apply msim_testq|apply msim_zerorow|apply msim_xnor|apply msim_gather|apply msim_and|apply msim_lowq
  |apply msim_andn|apply msim_testb].
  apply MR.valid_core in V. cbn [valid zero_mask_ok] in V.
  apply andb_true_iff in V as [_ K]. now apply negb_true_iff in K.
Qed.

(* The listing is in memory at its offset from [origin]; each instruction
   is fetched, decoded and executed where the evaluator placed it. *)
Lemma assembled_sim origin : forall ops base s carry ks c t kt bytes,
  MR.assemble ops = Some bytes ->
  MappedFetch.mapped (LinkedCalls.mem s) (origin + base) bytes ->
  fits64 (origin + base) (Z.of_nat (length bytes)) ->
  well_formed s -> related s carry ks c -> rip c = w64 (origin + base) ->
  MR.evaluate origin base s ks ops = Some (t, kt) ->
  exists c', run pol (length ops) c = Some c' /\ related t carry kt c' /\
    rip c' = w64 (origin + base + Z.of_nat (length bytes)).
Proof.
 induction ops as [|i ops IH];intros base s carry ks c t kt bytes Asm Map [Lo Hi] W R PC Ev.
 - injection Asm as <-;injection Ev as <- <-;exists c;split;[reflexivity|split;[exact R|]].
   cbn [length Z.of_nat];now rewrite Z.add_0_r.
 - unfold MR.assemble in Asm;cbn [forallb flat_map] in Asm.
   destruct (MR.valid i) eqn:V;[|discriminate];destruct (forallb MR.valid ops) eqn:Vs;[|discriminate].
   injection Asm as <-;cbn [MR.evaluate] in Ev;set (next:=base+Z.of_nat(length(encode i))) in Ev.
   destruct (MR.step origin next s ks i) as [[u l]|] eqn:One;[|discriminate];cbn [LinkedRun.bind] in Ev.
   pose proof (MR.valid_core _ V) as Core;destruct (encode_length _ Core) as [Len _].
   rewrite length_app,Nat2Z.inj_add in Hi.
   destruct (valid_sim next i V origin s carry ks c u l W R One) as [v [Exec [U At]]].
   destruct (MR.stable origin [i] base s ks u l ltac:(cbn [MR.evaluate];fold next;now rewrite One)) as [_ [Mem [_ NextW]]].
   assert (First:step pol c=Some v).
   { rewrite (step_encoded pol c (origin+base) i _ Core (rd_image W R Map) ltac:(rewrite PC;apply w64_small;lia)).
     rewrite <-Z.add_assoc;exact Exec. }
   destruct (IH next u carry l v t kt _ ltac:(unfold MR.assemble;now rewrite Vs)
     ltac:(rewrite Mem;intros j J;replace (origin+next+Z.of_nat j) with (origin+base+Z.of_nat(length(encode i)+j)) by (unfold next;lia);
           rewrite Map by (rewrite length_app;lia);rewrite app_nth2 by lia;f_equal;lia)
     ltac:(unfold fits64,next;lia) (NextW W) U At Ev) as [c' [Run [T End]]].
   exists c';split;[cbn [run length];now rewrite First|split;[exact T|]].
   rewrite End,length_app,Nat2Z.inj_add;unfold next;f_equal;ring.
Qed.

(* Lift a simulation into a byte-checked cursor. This deals once with the
   concrete memory check, fallthrough address and incoming carry flag. *)
Lemma cursor_sim n p q out c encoded (ev:option (cpu*MaskTransfer.bank)) :
 LinkedRun.checked_block p encoded ev=Some(q,out) ->
 (forall bytes u, encoded=Some bytes -> ev=Some(u,out) ->
   MappedFetch.mapped (LinkedCalls.mem(LinkedRun.machine p)) (LinkedRun.ip p) bytes ->
   fits64 (LinkedRun.ip p) (Z.of_nat(length bytes)) ->
   exists t, run pol n c=Some t /\ related u (LinkedRun.carry p) out t /\
             rip t=w64 (LinkedRun.ip p+Z.of_nat(length bytes))) ->
 exists t,run pol n c=Some t /\ related (LinkedRun.machine q) (LinkedRun.carry q) out t /\
          rip t=w64 (LinkedRun.ip q).
Proof.
 destruct encoded as [bytes|];[|discriminate]. intros X Body.
 pose proof (LinkedRun.checked_fits _ _ _ _ _ X) as Fit.
 destruct (LinkedRun.checked_inv _ _ _ _ _ X) as [u [Eval [Map ->]]].
 destruct (Body bytes u eq_refl Eval Map Fit) as [t [Run [End At]]].
 exists t;split;[exact Run|split;[exact End|]]. cbn [LinkedRun.ip];now rewrite w64_idem.
Qed.

(* Predicate evaluation projects the full masked-word interpreter. Reuse its
   linked execution for comparisons and unions, including high opmask bits. *)
Lemma passembled_sim origin s carry ops base ks c kt code :
  MW.assemble ops=Some code ->
  MappedFetch.mapped (LinkedCalls.mem s) (origin+base) code ->
  fits64 (origin+base) (Z.of_nat(length code)) ->
  well_formed s -> related s carry ks c -> rip c=w64(origin+base) ->
  PB.evaluate_at origin s ks base ops=Some kt ->
  exists t, run pol (length ops) c=Some t /\ related s carry kt t /\
    rip t=w64(origin+base+Z.of_nat(length code)).
Proof.
 intros Asm Map Fit WF Rel PC Ev.
 assert (Loaded:loaded c (origin+base) code).
 { exact (rd_image WF Rel Map). }
 destruct (MaskedWordsSim.execute_sim _ _ _ _ _ _ _ _ pol Asm Loaded Fit PC WF Rel)
   as (t & Run & [Mem [ZF [CF G]]] & At & [Vec Mask Acc]).
 exists t;split;[exact Run|split;[constructor|exact At]].
 - intros g;destruct (gpr_eqb g RAX) eqn:AX.
   + apply gpr_eqb_eq in AX;subst g;rewrite (Acc O),(proj1(proj2(PB.lanes _ _ _ _ _ _ O Ev)));symmetry;apply w64_small,(proj1 WF).
   + rewrite G by (intro Eq;subst;discriminate);apply (rel_reg _ _ _ _ Rel).
 - intros z j J;rewrite (Vec _ _ J),(proj1(PB.lanes _ _ _ _ _ _ j Ev));symmetry;apply w64_small,(proj1(proj2 WF)),J.
 - rewrite ZF;apply (rel_zf _ _ _ _ Rel).
 - rewrite CF;apply (rel_cf _ _ _ _ Rel).
 - intro x;rewrite Mem;apply (rel_mem _ _ _ _ Rel).
 - intros k j;destruct (Nat.ltb_spec j 64) as [J|J].
   + rewrite (Mask _ _ J);apply (proj2(proj2(PB.lanes _ _ _ _ _ _ j Ev))).
   + unfold kbit;now rewrite (proj2(Nat.ltb_ge _ _) J).
Qed.

Corollary masked_block_sim origin ops p ks q ks' c :
  MR.execute origin ops p ks = Some (q, ks') ->
  well_formed (LinkedRun.machine p) ->
  related (LinkedRun.machine p) (LinkedRun.carry p) ks c -> rip c = w64 (LinkedRun.ip p) ->
  exists c', run pol (length ops) c = Some c' /\
    related (LinkedRun.machine q) (LinkedRun.carry q) ks' c' /\ rip c' = w64 (LinkedRun.ip q).
Proof.
 intros X W R PC; eapply cursor_sim; [exact X|].
 intros bytes u Asm Ev Map Fit. set (off:=LinkedRun.ip p-origin) in Asm.
 assert (At:LinkedRun.ip p=origin+off) by (unfold off;lia).
 rewrite At in Map,Fit,PC |- *. eapply assembled_sim;eassumption.
Qed.

Corollary predicate_sim origin ops p ks q ks' c :
  PB.execute origin ops p ks = Some (q, ks') ->
  well_formed (LinkedRun.machine p) ->
  related (LinkedRun.machine p) (LinkedRun.carry p) ks c -> rip c = w64 (LinkedRun.ip p) ->
  exists c', run pol (length ops) c = Some c' /\
    related (LinkedRun.machine q) (LinkedRun.carry q) ks' c' /\ rip c' = w64 (LinkedRun.ip q).
Proof.
 intros X W R PC; unfold PB.execute in X; set (off:=LinkedRun.ip p-origin) in X.
 rewrite <-(MW.length_link ops off); eapply cursor_sim; [exact X|].
 intros bytes u Asm Ev Map Fit.
 assert (At:LinkedRun.ip p=origin+off) by (unfold off;lia).
 destruct (PB.evaluate_at origin (LinkedRun.machine p) ks off (MW.link off ops)) as [bank|] eqn:E;[|discriminate];injection Ev as <- <-.
 rewrite At in Map,Fit,PC |- *. eapply passembled_sim;eassumption.
Qed.

End Policy.
