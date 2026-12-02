(* Registers the prologue binds for the whole batch loop. *)
From Coq Require Import ZArith.
From Machine.core Require Import Bits State.
From Ed25519Simd.VerifyBatch Require Import Return.
Local Open Scope Z_scope.

Definition rows_left n := if w64 n <? 8 then 0 else w64(w64 n-8).
Definition output_registers e s := reg s R13=reg e RSI /\ reg s R14=output e.
Definition context_registers e s := reg s R15=scratch e /\ output_registers e s.
