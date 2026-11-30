From Coq Require Import List ZArith.
From Ed25519Simd.VerifyBatch Require Import Image HashEntry RejectDispatch RejectFinish.
Local Open Scope Z_scope.

(* Rejoin the batch wrapper at its TEST EAX. Its two paths either scatter
   zeros and exit the round, or pass the filtered lengths to SHA. *)
Definition bound pc text:=HashEntry.bound pc text /\ RejectDispatch.bound pc text /\
 RejectFinish.bound text /\ offset Continue<Z.of_nat(length text).
