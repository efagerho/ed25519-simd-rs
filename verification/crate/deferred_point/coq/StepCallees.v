(* The deferred ladder step's two callee images and the core contract of
   every entry, compiled as LadderStep.Callees. *)
From Coq Require Import ZArith.
From Machine Require Import sym.regions.Blocks.
From Ed25519Simd.Point Require Import Double DoubleBytes Add AddBytes AddPath Frame.
From Ed25519Simd.Point Require Audit Object.
Local Open Scope Z_scope.
Definition dsize := size (Doubling true).
Definition asize := size (Addition PrivateAffine).
Definition doubling_bytes := DoubleBytes.symbol_bytes.
Definition addition_bytes := AddBytes.symbol_bytes.
Lemma point_contract k : Ed25519Simd.Point.Audit.call k.
Proof. exact (Ed25519Simd.Point.Audit.core_return Ed25519Simd.Point.Object.assembled_deferred_point_correct k). Qed.
