(* The hash dispatch reads the eight eligibility bytes and the staged
   message lengths. *)
From Coq Require Import List ZArith.
From Machine.core Require Access.
From Machine.core.theory Require Permissions.
From Machine Require sym.regions.RegionAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition hash_permissions o (text:list Z) frame:=G.Permissions (Permissions.within o (Z.of_nat(length text)))
 (RegionAccess.in_regions [(frame+832,8);(frame+704,64)]).
