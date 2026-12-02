(* The copy loop reads the 128-byte pointer table and the 32-byte key and R
   encodings of each lane. Short windows may repeat the last pointers. *)
From Coq Require Import List ZArith.
From Machine.core.theory Require Permissions.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require PrepareCopies.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation text:=CommonBytes.symbol_bytes.

Definition ranges table (ptr:nat->bool->Z) :=
 (table,128)::flat_map (fun j=>[(ptr j false,32);(ptr j true,32)]) (seq 0 8).
Definition permissions bias table ptr := G.Permissions
 (Permissions.within (bias+PrepareCopies.common) (Z.of_nat(length text)))
 (RegionAccess.in_regions (ranges table ptr)).
