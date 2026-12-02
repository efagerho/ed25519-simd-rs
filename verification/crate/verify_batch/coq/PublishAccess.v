(* The prepared table pointers and eligibility bytes are published directly
   to the caller. The only data inputs are the offsets and the saved frame. *)
From Coq Require Import List ZArith.
From Machine.core Require Access.
From Machine.core.theory Require Permissions.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.PrepareChunk Require CommonBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=CommonBytes.symbol_bytes.
Local Notation origin:=CommonBytes.address.

Definition permissions bias top:=G.Permissions (Permissions.within (bias+origin) (Z.of_nat(length code)))
 (RegionAccess.in_regions [(bias+origin+274,16);(top-40,48)]).
