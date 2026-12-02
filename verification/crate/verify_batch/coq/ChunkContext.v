From Coq Require Import List ZArith Lia.
From Machine.core Require Import State.
From Ed25519Simd.VerifyBatch Require Import Return CallerSpills.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Local Open Scope Z_scope.

(* These caller values are reused when eight more descriptors enter the
   loop. R12, RSP and the outer register saves have their own exit clauses. *)
Section Iteration.
Context `{iteration:BatchWindow.t}.
Record bindings e s:Prop:=Bindings {
 arguments:Prologue.context_registers e s;
 descriptor:BatchWindow.next_descriptor e (reg s RBX);
 tables:CallerSpills.table_arguments e (byte s)
}.
End Iteration.
