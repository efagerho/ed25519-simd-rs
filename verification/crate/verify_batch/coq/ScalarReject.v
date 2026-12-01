(* Permissions for an entire call whose original signatures all have S >= L.
   The Rust inputs supply the descriptor array and the high signature halves. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls.
From Machine.core.theory Require Permissions BlockAccess.
From Ed25519Simd.VerifyBatch Require Import Policy Return.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.SignatureScalar Require ObjectBytes OrderBytes.
From Ed25519Simd.Zip215 Require ScatterBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition sig_ptr e j := descriptor (mem e) (regs e 7%nat) j 8.
Definition original_scalar e j := little_endian (s_bytes (read_input (mem e) (regs e 7%nat) j)).
Definition all_noncanonical e := forall j,(j<Scatter.count e)%nat -> Scalar.L<=original_scalar e j.
Definition texts pol pc text := [(pc,text);(CommonBytes.address,CommonBytes.symbol_bytes);
 (SignatureScalar.ObjectBytes.address,SignatureScalar.ObjectBytes.symbol_bytes);
 (ScatterBytes.address,ScatterBytes.symbol_bytes)] ++
 match pol with Zip215=>[] end.
Definition readable bias e x :=
 Permissions.within (sp e-1136) 1144 x ||
 Permissions.within (regs e 7%nat) (40*Z.of_nat(Scatter.count e)) x ||
 Permissions.within (bias+OrderBytes.address) 32 x ||
 existsb (fun j=>Permissions.within (sig_ptr e j+32) 32 x) (seq 0 (Scatter.count e)).
Definition permissions pol bias pc text e := G.Permissions
 (BlockAccess.image_byte bias (texts pol pc text)) (readable bias e).
