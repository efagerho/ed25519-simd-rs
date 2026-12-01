(* Resume on the key's physical validity mask. The decoder returns both
   bytes in RAX after checking the same coordinate finish for each input. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry.
From Machine.core Require State.
From Machine.core.theory Require Permissions Images BlockAccess.
From Machine Require sym.cursors.CursorProgram sym.cursors.Related.
From Ed25519Simd.Decode Require DecoderBytes ProductAccess.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require LinkedCore DecoderFinishCore DecoderExitAccess DecoderSetupAccess
 DecoderReturn RootDecision Selection EligibleLanes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Section Pair.
Context {window:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias:Z) (e:cpu).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation policy:=(store_policy e).
Local Notation atc:=(CursorProgram.at_cursor e (Return.writable e)).
Local Notation top:=(DecoderSpills.top pol e).
Local Notation glue:=(DecoderSetupAccess.glue bias).
Local Ltac reg At r := rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 At)) (proj2(proj2(proj2 At))) r).

Local Lemma switch k p ks s : KeyReturn.post pol bias e k -> SignatureFinish.enter bias (KeyReturn.returned k)=Some p ->
 DecoderFinish.entry true pol bias e p -> atc (KeyReturn.returned k) ks s ->
 exists t,G.run glue policy 7 s=Some t /\ atc p ks t.
Proof.
 intros K Go Ready At;destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (BatchDecode.decode_in pol)
   At (proj1(proj2 Ready)) Go) as (t & Raw & End).
 pose proof (KeyReturn.finish_result _ _ _ _ K) as F.
 pose proof (KeyReturn.test_result _ _ _ _ K) as Test.
 pose proof (RootTest.finish_arguments _ _ _ _ Test) as [_ [_ [_ [_ [_ [_ [_ [[_ [_ Count]] _]]]]]]]].
 assert (Start:State.rip s=Bits.w64(bias+DecoderBytes.address+190) /\ State.reg s State.R12=2).
 { split;[rewrite (proj1 At);apply f_equal;exact (ReturnedPoint.resume _ _ _ _ _ _ (FinishTrace.coordinates _ _ _ _ _ _ F))|].
   reg At State.R12;unfold KeyReturn.returned;rewrite (FinishTrace.callee_registers _ _ _ _ _ _ F) by discriminate;exact Count. }
 assert (Mapped:Images.images_ok bias [(DecoderBytes.address,DecoderBytes.symbol_bytes)] s).
 { eapply (LinkedCore.current_images _ _ _ site);[|exact At];intros a bs [Eq|[]];injection Eq as <- <-;apply BatchDecode.decode_in. }
 assert (RO:=LinkedCore.readonly_images _ _ _ site _ (DecoderSquareCore.member pol)).
 exists t;split;[exact (proj1(DecoderExitAccess.switch bias policy RO s t Mapped Start Raw))|exact End].
Qed.

Local Lemma pack d r ks s : DecoderReturn.post pol bias e d r ->
 DecoderReturn.execute bias (PairReturn.returned(DecoderReturn.points r))=Some(DecoderReturn.returned r) ->
 atc (PairReturn.returned(DecoderReturn.points r)) ks s ->
 exists t,G.run (DecoderExitAccess.permissions bias top) policy 10 s=Some t /\ atc (DecoderReturn.returned r) ks t.
Proof.
 intros Facts Go At;pose proof (DecoderReturn.decoded _ _ _ _ _ Facts) as Pair.
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (BatchDecode.decode_in pol) At
   (DecoderReturn.writes _ _ _ _ _ Facts) Go) as (t & Raw & End).
 pose proof (PairReturn.signature_entry _ _ _ _ Pair) as [_ [_ [_ [_ [_ [_ [_ [[_ [BP _]] _]]]]]]]].
 pose proof (PairReturn.signature_result _ _ _ _ Pair) as F.
 exists t;split;[|exact End];eapply (LinkedCore.checked_block _ _ _ site _ _ _ 222 10 _ _ _ _ _ (BatchDecode.decode_in pol)).
 - exact (BlockAccess.mapped_executable bias ProductAccess.images _ _ (or_introl eq_refl)).
 - apply DecoderExitAccess.restore;destruct (stack_ok _ (LoadedImage.site_placement site)) as [[L H] _].
   unfold DecoderSpills.top,BatchScalar.common_top,Rows.frame,Return.sp in *;destruct pol;lia.
 - exact At.
 - exact (PairReturn.at_masks _ _ _ _ Pair).
 - change (State.reg s State.RBP=top-8);reg At State.RBP;unfold PairReturn.returned.
   rewrite (FinishTrace.callee_registers _ _ _ _ _ _ F) by discriminate;change (regs(machine(PairReturn.sig_entry(DecoderReturn.points r))) 5%nat=top-8);rewrite BP;unfold DecoderSpills.top;ring.
 - exact Raw.
Qed.

Definition phases:=[DecoderFinishCore.permissions pol bias e false;glue;
 Permissions.join (Permissions.join (DecoderRootCore.permissions pol bias e true)
   (DecoderRootAccess.comparisons bias (BatchDecode.point e true))) (DecoderFinishCore.permissions pol bias e true);
 DecoderExitAccess.permissions bias top].
Definition ticks:=(DecoderCoordinateAccess.ticks+(7+(((DecoderRootAccess.test_ticks+19)+DecoderCoordinateAccess.ticks)+10)))%nat.
Local Ltac allow R:=lazymatch type of R with G.run ?p _ _ _=Some _=>
 eapply (Permissions.run_member phases p);[cbn [phases In];tauto|exact R] end.

Theorem from_key d bank decision r s : Selection.observe pol bias e d bank=Some decision ->
 DecoderReturn.observe pol bias e d bank=Some r -> DecoderReturn.post pol bias e d r ->
 atc (Selection.selection decision) (Selection.masks decision) s ->
 exists t,G.run (Permissions.union phases) policy ticks s=Some t /\
 atc (DecoderReturn.returned r) (DecoderReturn.result_masks r) t.
Proof.
 intros Seen Done Post At;destruct (DecoderReturn.steps _ _ _ _ _ _ Done) as (Key & KeyGo & Enter & Sig & Ret).
 pose proof (DecoderReturn.decoded _ _ _ _ _ Post) as Pair.
 pose proof (PairReturn.key_result _ _ _ _ Pair) as K.
 destruct (Selection.observed_steps _ _ _ _ _ _ Seen) as [Test Mask].
 rewrite (KeyReturn.observed_test _ _ _ _ _ _ Key) in Test;injection Test as TestEq;rewrite <-TestEq in Mask.
 destruct (FinishTrace.steps _ _ _ _ KeyGo) as [_ [Valid _]].
 set (key:=PairReturn.key(DecoderReturn.points r)) in *.
 change (RootAccept.execute bias (FinishTrace.test(KeyReturn.finished key)) (PowerWrites.return_masks(KeyReturn.power key))=
   Some(Selection.selection decision,Selection.masks decision)) in Mask.
 rewrite Valid in Mask;injection Mask as StateEq BankEq;rewrite <-StateEq,<-BankEq in At.
 destruct (DecoderFinishCore.from_validity _ _ _ site false _ _ _ _ (RootTest.finish_arguments _ _ _ _ (KeyReturn.test_result _ _ _ _ K))
   KeyGo (KeyReturn.finish_result _ _ _ _ K) At) as (a & KeyFinish & A).
 pose proof (PairReturn.signature_entry _ _ _ _ Pair) as Ready.
 destruct (switch _ _ _ _ K Enter Ready A) as (b & Call & B).
 destruct (DecoderFinishCore.finish _ _ _ site true _ _ _ _ Ready Sig (PairReturn.signature_result _ _ _ _ Pair) B)
   as (c & Signature & C).
 destruct (pack _ _ _ _ Post Ret C) as (t & Return & End).
 exists t;split;[|exact End]. unfold ticks;eapply Permissions.run_append;[allow KeyFinish|].
 eapply Permissions.run_append;[allow Call|];eapply Permissions.run_append;[allow Signature|allow Return].
Qed.
(* The caller saves the R mask and branches on scalar & key & R. These
   six instructions have no data-read operand on either branch. *)
Definition branch_permissions:=BlockAccess.text_only (bias+PrepareNative.common) PrepareChunk.CommonBytes.symbol_bytes.
Lemma eligible d r q s : DecoderReturn.post pol bias e d r -> EligibleLanes.execute bias (DecoderReturn.returned r)=Some q ->
 accounted e (Return.writable e) q -> atc (DecoderReturn.returned r) (DecoderReturn.result_masks r) s ->
 exists t,G.run branch_permissions policy 6 s=Some t /\ atc q (DecoderReturn.result_masks r) t.
Proof.
 intros Post Go Paid At;destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (BatchScalar.in_common pol)
   At Paid Go) as (t & Raw & End).
 exists t;split;[|exact End];eapply (LinkedCore.checked_block _ _ _ site _ _ _ 142 6 (fun _=>True) _ _ _ _ (BatchScalar.in_common pol)).
 - apply BlockAccess.text_executable.
 - BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor.
 - exact At.
 - exact (DecoderReturn.resumes _ _ _ _ _ Post).
 - exact I.
 - exact Raw.
Qed.
End Pair.
