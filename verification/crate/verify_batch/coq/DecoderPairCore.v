(* The phases of both coordinate finishes and the decoder's return, and the
   caller's five mask instructions, which leave data memory unchanged. *)
From Coq Require Import List ZArith.
From Machine.core.theory Require Permissions BlockAccess.
From Ed25519Simd.Decode Require DecoderBytes ProductAccess.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require BatchWindow BatchDecode PrepareNative BatchScalar DecoderFinishCore DecoderRootCore
 DecoderRootAccess DecoderExitAccess DecoderSetupAccess DecoderCoordinateAccess.
Import ListNotations. Local Open Scope Z_scope.

Section Pair.
Context {window:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias:Z) (e:State.state).
Local Notation top:=(BatchScalar.common_top pol e-112).
Local Notation glue:=(DecoderSetupAccess.glue bias).
Definition phases:=[DecoderFinishCore.permissions pol bias e false;glue;
 Permissions.join (Permissions.join (DecoderRootCore.permissions pol bias e true)
   (DecoderRootAccess.comparisons bias (BatchDecode.point e true))) (DecoderFinishCore.permissions pol bias e true);
 DecoderExitAccess.permissions bias top].
Definition ticks:=(DecoderCoordinateAccess.ticks+(7+(((DecoderRootAccess.test_ticks+19)+DecoderCoordinateAccess.ticks)+10)))%nat.
Definition branch_permissions:=BlockAccess.text_only (bias+PrepareNative.common) PrepareChunk.CommonBytes.symbol_bytes.
End Pair.
