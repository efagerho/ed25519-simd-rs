From Coq Require Import List ZArith.
From Ed25519Simd.VerifyBatch Require Import Image HashEntry.
Local Open Scope Z_scope.

(* Rejoin the batch wrapper at its TEST EAX: the dispatch to SHA as decoded
   from the linked symbol, and room for the continuation. *)
Definition bound pc text:=HashEntry.bound pc text /\ offset Continue<Z.of_nat(length text).
