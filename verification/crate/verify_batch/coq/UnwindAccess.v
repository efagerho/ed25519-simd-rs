(* Returning from preparation reads five saved GPRs and one return address. *)
From Coq Require Import List ZArith.
From Machine.core.theory Require Permissions.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Import Return BatchScalar.
From Ed25519Simd.VerifyBatch Require PrepareNative.
Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition permissions o (text:list Z) sp size:=G.Permissions
 (Permissions.within o (Z.of_nat(length text))) (Permissions.within sp size).
Definition common_perm bias pol e:=permissions (bias+PrepareNative.common) CommonBytes.symbol_bytes (common_top pol e-40) 48.
Definition access pol bias e:=match pol with Equations.Zip215=>common_perm bias pol e end.
