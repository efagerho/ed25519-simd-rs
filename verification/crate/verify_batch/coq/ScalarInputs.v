From Coq Require Import List ZArith Bool Lia.
From Machine.core Require State.
From Machine Require Import sym.regions.MemoryGeometry.
From Ed25519Simd.SignatureScalar Require ObjectBytes OrderBytes.
From Ed25519Simd.VerifyBatch Require Import Policy ScalarReject Return LoadedImage PrepareNative.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Local Open Scope Z_scope.

Definition borrowed e := forall j,(j<Scatter.count e)%nat ->
 let a:=sig_ptr e j in fits64 a 64 /\ (forall x,a<=x<a+64 -> ~writable e x).
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition encoding_ptr e j (sig:bool) :=
 descriptor (State.byte e) (State.reg e State.RDI) (BatchWindow.row e j) (if sig then 8 else 0).
Definition code := SignatureScalar.ObjectBytes.symbol_bytes.
Lemma scalar_in pol : In (PrepareNative.scalar,code) (children pol).
Proof. apply in_or_app;left;right;left;reflexivity. Qed.
Lemma order_in pol : In (OrderBytes.address,OrderBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;do 2 right;left;reflexivity. Qed.

End Iteration.
