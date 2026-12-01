(* Resume on the state returned by pow2 and reach the comparison of
   (uv)^(2e+1) with +1 and -1 on the same physical CPU. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry.
From Machine.core Require State.
From Machine.core.theory Require Permissions Images.
From Machine Require sym.cursors.CursorProgram sym.cursors.Related.
From Ed25519Simd.routes Require VectorProcedure.
From Ed25519Simd.Decode Require ProductAccess DecoderKernel DecoderBytes.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require LinkedCore DecoderFinish DecoderSquareCore DecoderRootAccess FinishSquare FinishProduct RootMasks RootAccept.
Local Open Scope Z_scope.
Module C:=CursorProgram.
Module G:=Machine.core.Access.

Section Root.
Context {window:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias:Z) (e:cpu).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation allowed:=(Return.writable e).
Local Notation policy:=(store_policy e).
Local Notation imgs:=(LinkedCore.child_images pol bias).
Local Notation stack:=(KeySquare.link_slot pol e).
Local Notation atc:=(C.at_cursor e allowed).
Let permits x:=proj2(Return.store_policy_spec e x).
Let placed:=LinkedCore.children_placed _ _ _ site.
Local Lemma decoder : imgs (bias+DecoderBytes.address) DecoderBytes.symbol_bytes.
Proof. eexists;split;[reflexivity|apply BatchDecode.decode_in]. Qed.
Local Lemma mapped p ks s : atc p ks s -> Images.images_ok bias ProductAccess.images s.
Proof. apply (LinkedCore.current_images _ _ _ site);exact (DecoderSquareCore.member pol). Qed.
Local Lemma ro : Images.readonly bias ProductAccess.images policy.
Proof. apply (LinkedCore.readonly_images _ _ _ site);exact (DecoderSquareCore.member pol). Qed.
Local Ltac reg At := rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 At)) (proj2(proj2(proj2 At))) _).

Lemma resume p q ks s : ip p=DecoderPower.return_pc bias -> DecoderFinish.enter bias p=Some q ->
 accounted e allowed q -> atc p ks s -> exists t,
 G.run (DecoderInputAccess.entry bias) policy 9 s=Some t /\ atc q ks t.
Proof.
 intros PC Enter Paid At.
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (BatchDecode.decode_in pol) At Paid Enter) as (t & Raw & End).
 exists t;split;[|exact End]. eapply DecoderRootAccess.to_finish;[exact (mapped _ _ _ At)|exact ro| |now rewrite (proj1 At),PC|exact Raw].
 destruct (proj1(LoadedImage.symbols _ _ _ _ (LoadedImage.site_image site) _ _ (BatchDecode.helper_in pol))) as [L H].
 assert (0xde0+32<=Z.of_nat(length Decode.HelperBytes.symbol_bytes)) by (vm_compute;discriminate).
 unfold fits64,DecoderInputAccess.field;lia.
Qed.

Definition permissions (sig:bool):=DecoderRootAccess.permissions bias (stack+8+DecoderFinish.power_offset sig)
 (BatchDecode.point e sig+960) stack.
Local Ltac segment := apply (C.segment_procedure e allowed policy imgs permits placed);exact decoder.
Local Lemma count_square : C.counted_procedure e allowed policy (5+DecoderRootAccess.square_ticks) (FinishSquare.evaluate bias).
Proof.
 unfold FinishSquare.evaluate,VectorProcedure.then_run;apply C.counted_bind;[segment|].
 unfold FinishSquare.call;apply (VectorProcedure.wrapped_count e allowed policy imgs permits placed);[exact decoder|exact decoder|segment].
Qed.
Local Lemma count_multiply : C.counted_procedure e allowed policy (1+(1+ProductAccess.loaded_ticks))
 (VectorProcedure.then_run (FinishProduct.pointer bias) (DecoderProduct.multiply_call bias)).
Proof. unfold VectorProcedure.then_run;apply C.counted_bind;[segment|exact (DecoderSquareCore.multiply_count _ _ _ site)]. Qed.

Theorem comparison sig p q ks s : DecoderFinish.entry sig pol bias e p -> FinishProduct.finish bias p=Some q ->
 accounted e allowed q -> atc p ks s -> exists t,G.run (permissions sig) policy DecoderRootAccess.test_ticks s=Some t /\ atc q ks t.
Proof.
 intros Entry Run Paid At;destruct (FinishSquare.from_entry _ _ _ _ _ site Entry) as (sq & Square & IP & Saved & _ & Same & _).
 unfold FinishProduct.finish,VectorProcedure.then_run in Run;rewrite Square in Run;cbn [bind] in Run.
 destruct (C.fixed_native _ _ _ _ _ _ _ _ (count_square _ _ ks Square) s At (proj1 Saved)) as (u & First & Mid).
 destruct (C.fixed_native _ _ _ _ _ _ _ _ (count_multiply _ _ ks Run) u Mid (proj1 Paid)) as (t & Last & End).
 destruct Entry as [PC [_ [_ [SP [DI [SI _]]]]]].
 pose proof (KeySquare.depth pol e) as Depth;destruct (stack_ok _ (LoadedImage.site_placement site)) as [[SL SH] _].
 assert (S:0<=stack-24 /\ stack<2^64) by lia.
 exists t;split;[|exact End];eapply Permissions.run_append.
 - apply DecoderRootAccess.square;[unfold fits64,DecoderFinish.power_offset;destruct sig;lia|exact S|exact (mapped _ _ _ At)|exact ro|
     now rewrite (proj1 At),PC|reg At;exact SI|reg At;exact SP|exact First].
 - apply DecoderRootAccess.multiply;[|exact S|exact (mapped _ _ _ Mid)|exact ro|now rewrite (proj1 Mid),IP|
     reg Mid;change (regs(machine sq) 7%nat+960=BatchDecode.point e sig+960);now rewrite Same,DI|reg Mid;change (regs(machine sq) 4%nat=stack);now rewrite Same|exact Last].
   destruct (scratch_ok _ (LoadedImage.site_placement site)) as [[L H] _];unfold fits64,BatchDecode.point,BatchDecode.point_offset;destruct sig;lia.
Qed.

Local Lemma compare_count first : C.counted_masks e allowed policy (3+length(RootMasks.ops first)) (RootMasks.execute first bias).
Proof.
 unfold RootMasks.execute;apply C.scalar_then;[segment|].
 intros p ks q out Run;exact (C.predicate_count _ _ _ _ _ _ _ _ _ Run).
Qed.
Local Lemma decision_count : C.counted_masks e allowed policy 19 (RootAccept.execute bias).
Proof.
 change 19%nat with ((3+length(RootMasks.ops true))+(5+((3+length(RootMasks.ops false))+1)))%nat.
 unfold RootAccept.execute;apply C.masks_then;[apply compare_count|];apply C.scalar_then;[segment|].
 apply C.masks_then;[apply compare_count|intros p ks q out Run;exact (C.transfer_count _ _ _ _ _ _ _ _ Run)].
Qed.

Theorem decision sig p ks q out s : RootAccept.execute bias p ks=Some(q,out) -> accounted e allowed q ->
 ip p=bias+DecoderBytes.address+952 -> regs(machine p) 7%nat=BatchDecode.point e sig -> atc p ks s ->
 exists t,G.run (DecoderRootAccess.comparisons bias (BatchDecode.point e sig)) policy 19 s=Some t /\ atc q out t.
Proof.
 intros Go Paid PC DI At;destruct (C.fixed_native _ _ _ _ _ _ _ _ (decision_count _ _ _ _ Go) s At (proj1 Paid)) as (t & Raw & End).
 exists t;split;[|exact End].
 eapply (LinkedCore.checked_block _ _ _ site _ _ _ 952 19 _ _ _ _ _ (BatchDecode.decode_in pol)).
 - apply DecoderInputAccess.fetch.
 - apply DecoderRootAccess.compare_operands.
   + destruct (scratch_ok _ (LoadedImage.site_placement site)) as [[L H] _];unfold fits64,BatchDecode.point,BatchDecode.point_offset;destruct sig;lia.
   + exact (proj1(LoadedImage.symbols _ _ _ _ (LoadedImage.site_image site) _ _ (BatchDecode.decode_in pol))).
 - exact At.
 - exact PC.
 - change (State.reg s State.RDI=BatchDecode.point e sig);reg At;exact DI.
 - exact Raw.
Qed.
End Root.
