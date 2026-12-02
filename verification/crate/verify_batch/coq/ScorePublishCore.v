(* Scatter's permissions, and those of the tail of a scored window: the
   scorer, scatter and the window decision. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Access.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Zip215 Require ScatterBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Return.
From Ed25519Simd.VerifyBatch Require ExitAccess.
Local Open Scope Z_scope.

Definition scatter_permissions bias e:=Machine.core.Access.Permissions
 (Permissions.within (bias+Zip215.ScatterBytes.address) (Z.of_nat(length Zip215.ScatterBytes.symbol_bytes)))
 (fun x=>Permissions.within (Rows.frame e+856) 80 x || Permissions.within (Rows.frame e-8) 8 x).

Definition permissions score bias pc text e:=Machine.core.theory.Permissions.join score
 (Machine.core.theory.Permissions.join (scatter_permissions bias e) (ExitAccess.permissions (bias+pc) text (Return.sp e))).
