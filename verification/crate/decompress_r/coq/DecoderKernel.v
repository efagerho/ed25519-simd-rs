From Coq Require Import List ZArith.
From Machine Require Import sym.assembly.Instructions.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes Program Kernels.
Import ListNotations. Local Open Scope Z_scope.

(* Each block stops before its following CALL or RET. Its scalar projection
   is the very instruction list used by the field arithmetic proof. *)
Inductive block := Seed | Convolve | Fold | Carry | Tighten | Square.
Definition body b := match b with
 | Seed=>Kernels.seed_columns | Convolve=>Kernels.convolve | Fold=>Kernels.fold_columns
 | Carry=>Kernels.carry | Tighten=>Kernels.tighten | Square=>Kernels.square end Program.code.
Definition image b := match b with
 | Seed | Convolve | Fold=>HelperBytes.symbol_bytes | _=>DecoderBytes.symbol_bytes end.
Definition start b := match b with Seed=>0xb90 | Convolve=>0xcb0 | Fold=>0xc01
 | Carry=>0xa7e | Tighten=>0x7b7 | Square=>0x59b end.
