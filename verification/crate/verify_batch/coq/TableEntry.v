(* Where the common preparation's CALL of the key-table builder points:
   the builder, its frame, the decoded key points and the table bytes. *)
From Coq Require Import List ZArith.
From Machine Require Import sym.regions.FlatMemory.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.KeyTable Require ObjectBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar.
Import ListNotations. Local Open Scope Z_scope.

Definition origin:=KeyTable.ObjectBytes.address.
Definition site:=PrepareNative.common.
Definition point e:=scratch e+1024.
Definition tables e:=scratch e+3584.
Definition frame pol e:=common_top pol e-112.
Lemma image pol:In (origin,KeyTable.ObjectBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;do 8 right;left;reflexivity. Qed.
