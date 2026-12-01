(* Entry-relative permissions for batches that stop before building any
   key table. The condition is stated on the original descriptor bytes. *)
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.cursors.LinkedCalls.
From Machine.core.theory Require Permissions BlockAccess.
From Machine Require sym.regions.RegionAccess.
From Ed25519 Require Optimized.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes PowAddress.
From Ed25519Simd.Pow2 Require ObjectBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Return ScalarReject.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition all_ineligible e:=forall i,(i<Scatter.count e)%nat ->
 ~Optimized.eligible_input Zip215 (read_input (mem e) (regs e 7%nat) i).
Definition images:=[(DecoderBytes.address,DecoderBytes.symbol_bytes);(HelperBytes.address,HelperBytes.symbol_bytes);
 (PowAddress.address,Pow2.ObjectBytes.symbol_bytes);(CommonBytes.address,CommonBytes.symbol_bytes)].
Definition ranges bias e:=[(sp e-4096,4104);(scratch e,3584);
 (bias+HelperBytes.address+0xde0,104);(bias+DecoderBytes.address+0xb00,168)].
Definition encoded e i x:=Permissions.within (descriptor (mem e) (regs e 7%nat) i 0) 32 x ||
 Permissions.within (ScalarReject.sig_ptr e i) 32 x.
Definition permissions pol bias pc text e:=Permissions.join (ScalarReject.permissions pol bias pc text e)
 (G.Permissions (BlockAccess.image_byte bias images) (fun x=>RegionAccess.in_regions (ranges bias e) x ||
    existsb (fun i=>encoded e i x) (seq 0 (Scatter.count e)))).

Inductive requests pol bias pc text e : G.permissions->Prop:=
 | scalars : ScalarReject.all_noncanonical e -> requests pol bias pc text e (ScalarReject.permissions pol bias pc text e)
 | points : all_ineligible e -> requests pol bias pc text e (permissions pol bias pc text e).
