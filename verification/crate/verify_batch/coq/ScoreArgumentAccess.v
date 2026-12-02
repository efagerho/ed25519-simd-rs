(* The parent reads two qwords and one byte to construct the scorer's
   arguments, before the same slots are overwritten. *)
From Coq Require Import List ZArith.
From Machine.core Require Access.
From Machine.core.theory Require Permissions.
From Machine Require sym.regions.RegionAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition ranges f:=[(f+832,8);(f+840,1);(f+944,8)].
Definition permissions origin (text:list Z) f:=G.Permissions
 (Permissions.within origin (Z.of_nat(length text))) (RegionAccess.in_regions (ranges f)).
