From Coq Require Import List ZArith.
From Machine Require Import sym.regions.Blocks sym.regions.MemoryTrace sym.regions.FlatMemory sym.regions.RegionResult.
From Ed25519Simd.Double4 Require Import Double4ABI.
From Machine Require Export sym.regions.MemoryGeometry.
From Machine Require Import sym.regions.ByteExecution.
From Ed25519Simd Require Export PointFrame.
Import ListNotations. Open Scope Z_scope.
Definition mapped := point_mapped abi_layout.
Definition valid_placement := point_placement.
Definition flat_frame := point_flat_frame abi_layout valid_placement.
Definition memory_safe := point_memory_safe abi_layout valid_placement.
Definition output_initialized := point_output_initialized abi_layout.
Definition input_t_unread p(initial final:state) :=
 exists fuel es,record_path fuel p abi_layout(fst initial)=Some(fst final,es) /\
 forall a,In a(flat_map(read_addresses p)(data_effects es)) ->fst a=point ->0<=snd a /\ snd a+64<=960.
