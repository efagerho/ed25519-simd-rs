From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry.
From Machine.core Require State Bits.
From Machine.core.theory Require Permissions BlockAccess Images.
From Machine Require sym.cursors.CursorProgram sym.cursors.Related.
From Ed25519Simd.routes Require VectorProcedure.
From Ed25519Simd.Decode Require ProductAccess DecoderKernel NativeProduct DecoderBytes HelperBytes.
From Ed25519Simd.KeyTable Require Import CallLayout.
From Ed25519Simd.KeyTable Require FieldAccess BuilderBlocks Fields TableProduct TableKernels TableColumn TableCoordinates TableLinear.
Import ListNotations. Local Open Scope Z_scope.
Module C:=CursorProgram.
Definition fields (bias:Z):=VectorProcedure.then_run (TableProduct.execute bias) (TableCoordinates.start bias).
Definition ticks:=(FieldAccess.ticks Fields.TwoDT+(FieldAccess.ticks Fields.YMinusX+
 (FieldAccess.ticks Fields.YPlusX+FieldAccess.ticks Fields.TwoZ)))%nat.
Section Site.
Variables (root:cpu) (bias:Z) (e:layout).
Hypothesis Site:environment root bias e.
Local Notation allowed:=(writable e).
Local Definition image o bs:=exists a,o=bias+a /\ In(a,bs) children.
Local Lemma placed o bs:image o bs -> fits64 o (Z.of_nat(length bs)) /\ available root allowed o bs.
Proof. intros [a [-> M]];apply (symbols _ _ _ (site_images Site)),M. Qed.
Local Ltac routine M:=eexists;split;[reflexivity|exact M].
Local Lemma counted pol (permit:forall x,allowed x -> State.writable pol x=true) :
 C.counted_procedure root allowed pol ticks (fields bias).
Proof.
 assert (B:image (base bias) text) by (routine builder_in).
 assert (D:image (bias+DecoderBytes.address) DecoderBytes.symbol_bytes) by (routine decoder_in).
 assert (H:image (bias+HelperBytes.address) HelperBytes.symbol_bytes) by (routine helper_in).
 assert (K:forall op,C.counted_procedure root allowed pol (FieldAccess.call_ticks op) (TableKernels.call bias op)).
 { intros op;unfold TableKernels.call,FieldAccess.call_ticks;apply (VectorProcedure.wrapped_count _ _ _ image permit placed);[exact B|exact D|].
   destruct op;[apply (ProductAccess.counted root allowed pol image bias permit placed D H)|..].
   all:apply (C.segment_procedure _ _ _ image permit placed);exact D. }
 assert (Col:forall f,C.counted_procedure root allowed pol (FieldAccess.ticks (TableLinear.operation f)) (TableColumn.execute bias f)).
 { intros f;destruct f;unfold TableColumn.execute,VectorProcedure.then_run,FieldAccess.ticks;
   apply C.counted_bind;[apply (C.segment_procedure _ _ _ image permit placed);exact B|apply K|apply (C.segment_procedure _ _ _ image permit placed);exact B|apply K|apply (C.segment_procedure _ _ _ image permit placed);exact B|apply K]. }
 unfold fields,ticks,TableCoordinates.start,TableProduct.execute,VectorProcedure.then_run.
 apply C.counted_bind.
 - unfold FieldAccess.ticks;apply C.counted_bind;[apply (C.segment_procedure _ _ _ image permit placed);exact B|apply K].
 - apply C.counted_bind;[apply (Col Fields.Difference)|];apply C.counted_bind;[apply (Col Fields.Sum)|apply (Col Fields.Twice)].
Qed.
Theorem checked p ks q : ip p=base bias+124 -> regs(machine p) 12%nat=point_ptr e ->
 regs(machine p) 4%nat=stage e -> fields bias p=Some q -> BuilderBlocks.checked root bias e p ks q ks.
Proof.
 intros PC Pt Sp Run;eapply (BuilderBlocks.certify _ _ _ Site ticks) with
 (pre:=FieldAccess.at_ bias (point_ptr e) (stage e) 124).
 - intros pol Permit;exact (counted pol Permit p q ks Run).
 - intros s [Ip [W [_ R]]];split;[now rewrite Ip,PC|].
   rewrite !(Related.rd_reg _ _ _ _ W R);exact (conj Pt Sp).
 - intros pol RO;set (perm:=BuilderBlocks.field_permissions bias e).
   assert (F:forall op,BlockAccess.fragment perm pol bias FieldAccess.images (FieldAccess.ticks op)
    (FieldAccess.at_ bias (point_ptr e) (stage e) (FieldAccess.start op))
    (FieldAccess.at_ bias (point_ptr e) (stage e) (TableKernels.site op+5))).
   { intro op;apply FieldAccess.field;[exact RO|apply point_fit,(site_placement Site)| | |].
     - pose proof(depth e (site_placement Site));destruct(stack_fit _ (site_placement Site));lia.
     - exact (proj1 (symbols _ _ _ (site_images Site) _ _ builder_in)).
     - destruct (proj1 (symbols _ _ _ (site_images Site) _ _ helper_in)) as [L H].
       change (bias+HelperBytes.address+Z.of_nat(length HelperBytes.symbol_bytes)<=2^64) in H;
       assert (3584<=Z.of_nat(length HelperBytes.symbol_bytes)) by (vm_compute;discriminate);lia. }
   unfold ticks. eapply BlockAccess.compose;[exact RO|apply (F Fields.TwoDT)|].
   eapply BlockAccess.compose;[exact RO|apply (F Fields.YMinusX)|].
   eapply BlockAccess.compose;[exact RO|apply (F Fields.YPlusX)|].
   intros s t M A R;split;[exact (proj1(F Fields.TwoZ s t M A R))|exact I].
Qed.
End Site.
