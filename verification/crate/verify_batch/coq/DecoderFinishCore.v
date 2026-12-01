(* The same counted finish returns the coordinates of the key or R. Keep
   the physical CPU at the validity test so callers can compose it directly. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry.
From Machine.core Require State.
From Machine.core.theory Require Permissions Images.
From Machine Require sym.cursors.CursorProgram sym.cursors.Related.
From Ed25519Simd.routes Require VectorProcedure.
From Ed25519Simd.Decode Require ProductAccess DecoderBytes HelperBytes.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require LinkedCore DecoderSquareCore DecoderCoordinateAccess DecoderRootCore
 DecoderFrame DecoderProduct DecoderFinish RootCandidate RootMultiply RootAdjusted RootParity RootSign
 ProjectiveOne ExtendedPoint FinishRet ReturnedPoint FinishTrace.
Local Open Scope Z_scope.
Module C:=CursorProgram.
Module G:=Machine.core.Access.

Section Finish.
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
Local Lemma helper : imgs (bias+Decode.HelperBytes.address) Decode.HelperBytes.symbol_bytes.
Proof. eexists;split;[reflexivity|apply BatchDecode.helper_in]. Qed.
Local Ltac segment := apply (C.segment_procedure e allowed policy imgs permits placed);exact decoder.
Local Ltac masked := intros p ks q out Run;exact (C.masked_count _ _ _ _ _ _ _ _ _ Run).
Local Notation multiply := (DecoderSquareCore.multiply_count _ _ _ site).
Local Lemma candidate : C.counted_procedure e allowed policy (1+((1+ProductAccess.loaded_ticks)+5)) (RootCandidate.execute bias).
Proof. unfold RootCandidate.execute,VectorProcedure.then_run;apply C.counted_bind;[segment|];apply C.counted_bind;[exact multiply|segment]. Qed.
Local Lemma adjust : C.counted_masks e allowed policy ((1+((6+ProductAccess.ticks)+1))+6) (RootAdjusted.execute bias).
Proof.
 unfold RootAdjusted.execute;apply C.scalar_then;[|masked].
 unfold RootMultiply.execute;apply (VectorProcedure.wrapped_count e allowed policy imgs permits placed);[exact decoder|exact decoder|].
 unfold RootMultiply.body,VectorProcedure.then_run;apply C.counted_bind;[segment|].
 exact (ProductAccess.counted e allowed policy imgs bias permits placed decoder helper).
Qed.
Local Lemma sign : C.counted_masks e allowed policy ((11+3)+(2+5)) (RootSign.execute bias).
Proof. unfold RootSign.execute,RootParity.execute;apply C.masks_then;apply C.scalar_then;[segment|masked|segment|masked]. Qed.
Local Lemma coordinates : C.counted_procedure e allowed policy ((5+(1+((1+ProductAccess.loaded_ticks)+(5+(1+6)))))+2)
 (ReturnedPoint.execute bias).
Proof.
 unfold ReturnedPoint.execute,ExtendedPoint.execute,ProjectiveOne.execute,VectorProcedure.then_run.
 repeat first [exact multiply|solve [segment]|apply C.counted_bind].
Qed.
Definition permissions sig:=DecoderCoordinateAccess.permissions bias (BatchDecode.point e sig)
 (stack+8+DecoderFinish.power_offset sig) stack.

Theorem from_validity sig p ks r s : DecoderFinish.entry sig pol bias e p -> FinishTrace.execute bias p ks=Some r ->
 FinishTrace.post sig pol bias e p r -> atc (FinishTrace.validity r) (FinishTrace.test_masks r) s ->
 exists t,G.run (permissions sig) policy DecoderCoordinateAccess.ticks s=Some t /\
 atc (FinishTrace.returned r) (FinishTrace.masks r) t.
Proof.
 intros Entry Run Facts At;destruct (FinishTrace.steps _ _ _ _ Run) as (_ & _ & D & k & E & F & H).
 pose proof (C.fixed_compose _ _ _ _ _ _ _ _ _ _ _ (candidate _ _ _ D)
   (C.fixed_compose _ _ _ _ _ _ _ _ _ _ _ (adjust _ _ _ _ E)
     (C.fixed_compose _ _ _ _ _ _ _ _ _ _ _ (sign _ _ _ _ F) (coordinates _ _ _ H)))) as All.
 pose proof (ReturnedPoint.writes _ _ _ _ _ _ (FinishTrace.coordinates _ _ _ _ _ _ Facts)) as Paid.
 destruct (C.fixed_native _ _ _ _ _ _ _ _ All s At (proj1 Paid)) as (t & Raw & End).
 pose proof (KeySquare.depth pol e) as Depth;destruct (stack_ok _ (LoadedImage.site_placement site)) as [[SL SH] _].
 destruct (scratch_ok _ (LoadedImage.site_placement site)) as [[L U] _].
 pose proof (LoadedImage.site_image site) as I.
 destruct (proj1(LoadedImage.symbols _ _ _ _ I _ _ (BatchDecode.helper_in pol))) as [HL HH].
 destruct (proj1(LoadedImage.symbols _ _ _ _ I _ _ (BatchDecode.decode_in pol))) as [DL DH].
 assert (0xe20+40<=Z.of_nat(length Decode.HelperBytes.symbol_bytes)) by (vm_compute;discriminate).
 assert (0xb80+40<=Z.of_nat(length DecoderBytes.symbol_bytes)) by (vm_compute;discriminate).
 assert (Ro:=LinkedCore.readonly_images _ _ _ site _ (DecoderSquareCore.member pol)).
 pose proof (LinkedCore.current_images _ _ _ site _ _ _ _ (DecoderSquareCore.member pol) At) as Map.
 destruct Entry as [_ [_ [_ [SP [DI [SI _]]]]]].
 destruct (FinishTrace.test_result _ _ _ _ _ _ Facts) as [_ [_ [_ [Regs _]]]].
 pose proof (FinishTrace.validity_registers _ _ _ _ _ _ Facts) as GP.
 assert (Pre:State.rip s=Bits.w64(bias+DecoderBytes.address+1076) /\ DecoderCoordinateAccess.pointers
    (BatchDecode.point e sig) (stack+8+DecoderFinish.power_offset sig) stack s).
 { split;[now rewrite (proj1 At),(proj1(FinishTrace.validity_position _ _ _ _ _ _ Facts))|].
   unfold DecoderCoordinateAccess.pointers;repeat split;
    rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 At)) (proj2(proj2(proj2 At))) _);
    rewrite GP,Regs by discriminate;assumption. }
 exists t;split;[|exact End].
 eapply (proj1 (DecoderCoordinateAccess.tail bias _ _ stack policy Ro _ _ _ _ _ s t Map Pre Raw)).
 Unshelve.
 - unfold fits64,BatchDecode.point,BatchDecode.point_offset;destruct sig;lia.
 - unfold fits64,DecoderFinish.power_offset;destruct sig;lia.
 - lia.
 - unfold fits64;lia.
 - unfold fits64;lia.
Qed.

Theorem finish sig p ks r s : DecoderFinish.entry sig pol bias e p -> FinishTrace.execute bias p ks=Some r ->
 FinishTrace.post sig pol bias e p r -> atc p ks s ->
 exists t,G.run (Permissions.join (Permissions.join (DecoderRootCore.permissions pol bias e sig)
  (DecoderRootAccess.comparisons bias (BatchDecode.point e sig))) (permissions sig)) policy
 ((DecoderRootAccess.test_ticks+19)+DecoderCoordinateAccess.ticks) s=Some t /\ atc (FinishTrace.returned r) (FinishTrace.masks r) t.
Proof.
 intros Entry Run Facts At;destruct (FinishTrace.steps _ _ _ _ Run) as [Test [Decision _]].
 destruct (FinishTrace.test_result _ _ _ _ _ _ Facts) as [PC [Paid [_ [Regs _]]]].
 destruct (DecoderRootCore.comparison _ _ _ site sig _ _ _ _ Entry Test Paid At) as (cmp & First & TestAt).
 pose proof Entry as [_ [_ [_ [_ [DI _]]]]];assert (Ptr:regs(machine(FinishTrace.test r)) 7%nat=BatchDecode.point e sig) by (rewrite Regs by discriminate;exact DI).
 pose proof (proj2(FinishTrace.validity_position _ _ _ _ _ _ Facts)) as ValidPaid.
 destruct (DecoderRootCore.decision _ _ _ site sig _ _ _ _ _ Decision ValidPaid PC Ptr TestAt) as (v & Middle & Valid).
 destruct (from_validity sig p ks r v Entry Run Facts Valid) as (t & Last & End).
 exists t;split;[eapply Permissions.run_join;[eapply Permissions.run_join;eassumption|exact Last]|exact End].
Qed.
End Finish.
