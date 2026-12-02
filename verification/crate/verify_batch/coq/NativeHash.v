(* The SHA-512 image and the descriptor fields the batch wrapper passes. *)
From Coq Require Import List ZArith Lia.
From Ed25519Simd.Sha512Challenge Require ObjectBytes LiteralBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require HashLayout.
Import ListNotations. Local Open Scope Z_scope.

Definition code:=Sha512Challenge.ObjectBytes.symbol_bytes.
Definition literal:=Sha512Challenge.LiteralBytes.address.
Lemma literal_image pol : In (literal,Sha512Challenge.LiteralBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;do 4 right;left;reflexivity. Qed.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition row:=HashLayout.row.
Definition field e j:=descriptor (State.byte e) (State.reg e State.RDI) (BatchWindow.row e j).
End Iteration.
