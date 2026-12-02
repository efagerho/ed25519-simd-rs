(* The scorer's address and image, and the code of the batch wrapper's
   argument block before the CALL of the scorer. *)
From Coq Require Import List ZArith.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage.
From Ed25519Simd.VerifyBatch Require ScoreArgsNative.
Import ListNotations. Local Open Scope Z_scope.

Definition callee pol:=match pol with Zip215=>Zip215.DecodedBytes.address end.
Definition code pol:=match pol with Zip215=>Zip215.DecodedBytes.symbol_bytes end.
Lemma image pol: In (callee pol,code pol) (children pol).
Proof. apply in_or_app;right;destruct pol;cbn [callee code];left;reflexivity. Qed.
Definition bound (pol:Equations.policy) pc text:=ScoreArgsNative.bound pc text /\ (535<length text)%nat.
