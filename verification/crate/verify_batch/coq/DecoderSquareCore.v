(* Reuse the arithmetic proof's actual cursor after the first transpose to
   check the field multiplication and resume after its outer RET. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry.
From Machine Require sym.masks.MaskTransfer.
From Machine Require sym.cursors.CursorProgram sym.cursors.Related.
From Ed25519Simd.routes Require VectorProcedure.
From Ed25519Simd.Decode Require ProductAccess DecoderBytes HelperBytes.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require LinkedCore KeySquare DecoderSquareAccess.
Import ListNotations. Local Open Scope Z_scope.
Module C:=CursorProgram.

Section Square.
Variables (pol:Ed25519.Equations.policy) (bias:Z) (e:cpu).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation imgs:=(LinkedCore.child_images pol bias).
Local Notation allowed:=(Return.writable e).
Local Notation policy:=(store_policy e).
Let permits x:=proj2(Return.store_policy_spec e x).
Let placed:=LinkedCore.children_placed _ _ _ site.
Local Lemma decoder : imgs (bias+DecoderBytes.address) DecoderBytes.symbol_bytes.
Proof. eexists;split;[reflexivity|apply BatchDecode.decode_in]. Qed.
Local Lemma helper : imgs (bias+HelperBytes.address) HelperBytes.symbol_bytes.
Proof. eexists;split;[reflexivity|apply BatchDecode.helper_in]. Qed.
Local Ltac segment := apply (C.segment_procedure e allowed policy imgs permits placed);exact decoder.

Lemma multiply_count : C.counted_procedure e allowed policy (1+ProductAccess.loaded_ticks) (DecoderProduct.multiply_call bias).
Proof.
 change ProductAccess.loaded_ticks with ((5+ProductAccess.ticks)+1)%nat.
 unfold DecoderProduct.multiply_call;apply (VectorProcedure.wrapped_count e allowed policy imgs permits placed);
 [exact decoder|exact decoder|].
 unfold DecoderProduct.multiply_body,VectorProcedure.then_run;apply C.counted_bind;[segment|].
 apply (ProductAccess.counted e allowed policy imgs bias permits placed decoder helper).
Qed.

Local Lemma counted : C.counted_procedure e allowed policy (1+(1+ProductAccess.loaded_ticks)) (KeySquare.square bias).
Proof. unfold KeySquare.square,VectorProcedure.then_run;apply C.counted_bind;[segment|exact multiply_count]. Qed.

Lemma from_words p q ks sq out : BatchDecode.transpose bias p=Some q ->
 KeySquare.square_input bias p ks=Some(sq,out) -> C.fixed e allowed policy DecoderSquareAccess.ticks q ks sq out.
Proof.
 intros Load;unfold KeySquare.square_input,DecoderSave.save_input,BatchDecode.unpack,DecoderUnpack.take_signs.
 rewrite Load;cbn [bind]. destruct (MaskTransfer.tick (MaskTransfer.Signs 2 6) q ks) as [[p1 k1]|] eqn:A;[|discriminate].
 destruct (MaskTransfer.tick (MaskTransfer.ToEax 2) p1 k1) as [[p2 k2]|] eqn:B;[|discriminate].
 destruct (segment _ _ 15 p2) as [y|] eqn:Y;[|discriminate];cbn [bind option_map].
 destruct (DecoderSave.preserve bias y) as [saved|] eqn:S;[|discriminate];cbn [bind option_map].
 destruct (KeySquare.square bias saved) as [last|] eqn:Sq;[|discriminate];intros [= <- <-].
 change DecoderSquareAccess.ticks with (1+(1+(15+(5+(1+(1+((5+ProductAccess.ticks)+1)))))))%nat.
 eapply C.fixed_compose;[exact (C.transfer_count _ _ _ _ _ _ _ _ A)|].
 eapply C.fixed_compose;[exact (C.transfer_count _ _ _ _ _ _ _ _ B)|].
 eapply C.fixed_compose;[eapply (C.fixed_segment e allowed policy imgs permits placed);[exact decoder|exact Y]|].
 eapply C.fixed_compose;[eapply (C.fixed_segment e allowed policy imgs permits placed);[exact decoder|exact S]|exact (counted _ _ k2 Sq)].
Qed.

Lemma member a bs : In (a,bs) ProductAccess.images -> In (a,bs) (LoadedImage.children pol).
Proof. intros [Eq|[Eq|[]]];injection Eq as <- <-;[apply BatchDecode.decode_in|apply BatchDecode.helper_in]. Qed.

Theorem square signature p q ks sq out s : BatchDecode.transpose bias p=Some q ->
 KeySquare.square_input bias p ks=Some(sq,out) -> WriteTrace.confined allowed (log sq) ->
 C.at_cursor e allowed q ks s -> State.rip s=Bits.w64(bias+DecoderBytes.address+355) ->
 State.reg s State.RDI=BatchDecode.point e signature -> State.reg s State.RSP=KeySquare.link_slot pol e ->
 exists t,Machine.core.Access.run (DecoderSquareAccess.permissions bias (BatchDecode.point e signature)
   (KeySquare.link_slot pol e)) policy DecoderSquareAccess.ticks s=Some t /\ C.at_cursor e allowed sq out t.
Proof.
 intros Load Run Paid Cur PC DI SP;destruct (C.fixed_native _ _ _ _ _ _ _ _ (from_words _ _ _ _ _ Load Run) s Cur Paid)
   as (t & Raw & At).
 exists t;split;[|exact At];eapply DecoderSquareAccess.square;[| |exact (LinkedCore.readonly_images _ _ _ site _ member)|
   exact (LinkedCore.current_images _ _ _ site _ _ _ _ member Cur)|exact PC|exact DI|exact SP|exact Raw].
 - destruct(scratch_ok _ (LoadedImage.site_placement site)) as [[Lo Hi] _];unfold BatchDecode.point,BatchDecode.point_offset,fits64;destruct signature;lia.
 - destruct(stack_ok _ (LoadedImage.site_placement site)) as [[Lo Hi] _];pose proof(KeySquare.depth pol e);lia.
Qed.
End Square.
