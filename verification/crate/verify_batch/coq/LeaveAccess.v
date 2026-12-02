(* A window rejoins the parent at the status test. On return the five POPs
   and RET read the 48 bytes ending just above the caller's return address. *)
From Coq Require Import List ZArith.
From Machine.core.theory Require Permissions.
Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition permissions o (text:list Z) top:=G.Permissions
 (Permissions.within o (Z.of_nat(length text))) (Permissions.within (top-40) 48).
