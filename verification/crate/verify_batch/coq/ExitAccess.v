(* The window decision reads the five saved registers and the return slot. *)
From Coq Require Import List ZArith.
From Machine.core Require Access.
From Machine.core.theory Require Permissions.
Local Open Scope Z_scope.

Definition permissions o (text:list Z) top:=Machine.core.Access.Permissions
 (Permissions.within o (Z.of_nat(length text))) (Permissions.within (top-40) 48).
