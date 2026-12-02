(* Scatter reads a bounded metadata record and the caller's return word.
   Both error exits obey the same footprint as a successful scatter. *)
From Coq Require Import List ZArith Bool.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Zip215 Require ScatterBytes.
Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=Zip215.ScatterBytes.symbol_bytes.

Definition permissions origin meta top:=G.Permissions (Permissions.within origin (Z.of_nat(length code)))
 (fun x=>Permissions.within meta 80 x || Permissions.within top 8 x).
