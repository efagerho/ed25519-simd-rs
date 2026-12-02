(* The two callees of the ladder step: their linked bytes and the core
   contracts their component theorems prove for exactly those bytes. *)
From Coq Require Import List ZArith.
From Ed25519Simd.Double4 Require Audit Object.
From Ed25519Simd.CachedAdd Require Audit Object.
Local Open Scope Z_scope.

Definition dsize := Z.of_nat(length Ed25519Simd.Double4.Object.object_bytes).
Definition asize := Z.of_nat(length Ed25519Simd.CachedAdd.Object.object_bytes).
Definition doubling_bytes := Ed25519Simd.Double4.Object.object_bytes.
Definition addition_bytes := Ed25519Simd.CachedAdd.Object.object_bytes.
Lemma double_contract : Ed25519Simd.Double4.Audit.call doubling_bytes.
Proof. exact (Ed25519Simd.Double4.Audit.core_return _ Ed25519Simd.Double4.Object.assembled_double4_correct). Qed.
Lemma add_contract : Ed25519Simd.CachedAdd.Audit.call addition_bytes.
Proof. exact (Ed25519Simd.CachedAdd.Audit.core_return _ Ed25519Simd.CachedAdd.Object.assembled_cached_add_correct). Qed.
