(* The empty branch fetches four instructions and reads the caller's return
   address. Its executable and readable intervals are independent. *)
From Coq Require Import ZArith.
From Machine.core Require State Access.
From Machine.core.theory Require Permissions.
Local Open Scope Z_scope.

Definition access origin (text:list Z) stack :=
 Access.Permissions (Permissions.within origin (Z.of_nat(length text))) (Permissions.within stack 8).
Definition no_stores := State.Policy (fun _ => false).
