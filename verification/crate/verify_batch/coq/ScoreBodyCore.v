(* The ZIP-215 scorer's permissions. *)
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require ScoreAccess.

Definition permissions pol bias (e:State.state):=match pol with
 | Equations.Zip215=>ScoreAccess.permissions bias e end.
