From Coq Require Import List ZArith.
From Machine Require Import sym.regions.Blocks sym.regions.MemoryTrace sym.regions.FlatMemory sym.regions.RegionResult.
From Ed25519Simd.CachedAdd Require Import CachedAddABI.
From Machine Require Export sym.regions.MemoryGeometry.
From Machine Require Import sym.regions.ByteExecution.
From Ed25519Simd Require Export PointFrame.
Import ListNotations. Open Scope Z_scope.
Section Mode.
Variable affine:bool.
Definition mapped := point_mapped (abi_layout affine).
Definition valid_placement loc size pad := point_placement loc size pad /\
 fits64(origin loc cached)(cache_length affine) /\ origin loc cached mod 64=0 /\
 disjoint(origin loc cached)(cache_length affine)(origin loc point)1280 /\
 disjoint(origin loc cached)(cache_length affine)(origin loc scratch-16)(1312+pad) /\
 disjoint(origin loc cached)(cache_length affine)(code_base loc)size.
Definition flat_frame := point_flat_frame (abi_layout affine) valid_placement.
Definition memory_safe := point_memory_safe (abi_layout affine) valid_placement.
Definition output_initialized := point_output_initialized (abi_layout affine).
End Mode.

Definition cache_contract p affine initial final :=
 (forall off,memory(snd final)(cached,off)=memory(snd initial)(cached,off)) /\
 exists fuel es,record_path fuel p(abi_layout affine)(fst initial)=Some(fst final,es) /\
 forall a,In a(flat_map(read_addresses p)(data_effects es)) ->fst a=cached ->
 0<=snd a /\ snd a+64<=cache_length affine.
