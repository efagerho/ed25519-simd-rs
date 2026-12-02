From Coq Require Import ZArith.
From Coqprime.elliptic Require GZnZ.
From Curve25519.group Require Import PrimeField.
From Curve25519 Require Import Field Scalar.
From Curve25519.group Require Import Affine SignedMultiple DoubleScalar.
From Curve25519.group Require Export PointEncoding.
Local Open Scope Z_scope.

Inductive policy := Zip215.

(* RFC 8032 base point. Both coordinates are their canonical representatives. *)
Definition generator := Point
  (residue 15112221349535400772501151409588531511454012693041857206046113283949847762202)
  (residue 46316835694926478169428394003475163141307993866256225615783033603165251855960)
  ltac:(apply GZnZ.zirr; vm_compute; reflexivity).

Definition group_equation mode s k A R :=
 let left := scale s generator in
 let right := plus R (scale k A) in
 match mode with
 | Zip215 => multiple 8 left = multiple 8 right
 end.

(* The ladder computes the difference once. The cofactored check consumes it. *)
Definition verification_point s k A := combination s k generator A.

Definition zip215_R w Q := exists R, decodes w R /\ multiple 8 (plus Q (negative R))=identity.

Definition check_point mode w Q := match mode with
 | Zip215 => zip215_R w Q
 end.

(* Preparation decodes both points before the optimized scorer runs. *)
Definition eligible s key r :=
 s<L /\ (exists R, decodes r R) /\
 exists A, decodes key A.
