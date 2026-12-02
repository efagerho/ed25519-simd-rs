(* The SHA-512 callee and the code of the batch wrapper's hash dispatch. *)
From Coq Require Import List ZArith.
From Ed25519Simd.Sha512Challenge Require ObjectBytes.
From Ed25519Simd.VerifyBatch Require Import Policy LoadedImage.
From Ed25519Simd.VerifyBatch Require DispatchNative.
Import ListNotations. Local Open Scope Z_scope.

Definition callee:=Sha512Challenge.ObjectBytes.address.
Definition bound pc text:=DispatchNative.bound pc text /\ (458<List.length text)%nat.
Lemma in_image pol:In (callee,Sha512Challenge.ObjectBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;do 3 right;left;reflexivity. Qed.
