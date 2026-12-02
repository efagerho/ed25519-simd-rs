(* An encoding decodes when its Y has a square root for X. *)
From Coq Require Import ZArith.
From Curve25519 Require Import Field.
From Curve25519.group Require Import PrimeField Affine Decompression PointEncoding.
From Ed25519Simd.VerifyBatch Require Import BatchDecode.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Local Open Scope Z_scope.

Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition decodes sig e j:=exists x,on_curve x (residue (original_encoding sig e j mod 2^255)).
Definition decodable:=decodes false.
Lemma signed_encoding sig e j : decodes sig e j <->
 exists a,PointEncoding.decodes (BatchDecode.original_encoding sig e j) a.
Proof. apply PointEncoding.signed_encoding. Qed.
End Iteration.
