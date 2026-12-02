From Machine Require Import sym.regions.ByteExecution.
From Coq Require Import List ZArith.
From Machine Require Import sym.regions.Blocks sym.regions.MemoryTrace sym.regions.FlatMemory.
From Ed25519Simd.Scalar Require Import ScalarABI.
From Machine Require Export sym.regions.MemoryGeometry.
Import ListNotations. Open Scope Z_scope.
Definition caller_slot : pointer := (stack,0).
Definition allowed_write c := match c with VectorCell a=>vector_in output 320 a | ReturnSlot _=>False end.
Definition mapped c := match c with VectorCell a=>vector_in output 320 a \/vector_in input 512 a
 | ReturnSlot a=>a=caller_slot end.
Definition valid_placement loc size :=
 fits64(origin loc output)320 /\ fits64(origin loc input)512 /\
 fits64(origin loc stack)8 /\origin loc stack mod 16=8 /\
 fits64(code_base loc)size /\0<=caller_pc loc<2^64 /\
 ~(code_base loc<=caller_pc loc<code_base loc+size) /\
 disjoint(origin loc output)320(origin loc input)512 /\
 disjoint(origin loc output)320(origin loc stack)8 /\
 disjoint(origin loc output)320(code_base loc)size /\
 disjoint(origin loc input)512(origin loc stack)8 /\
 disjoint(origin loc input)512(code_base loc)size /\
 disjoint(origin loc stack)8(code_base loc)size.
Definition writable_byte loc x := origin loc output<=x<origin loc output+320.
Definition flat_frame p size := placed_frame p (fun loc=>valid_placement loc size) mapped writable_byte (fun loc=>origin loc stack).
Definition memory_safe p size := frame_safe p abi_layout allowed_write caller_slot (fun loc=>valid_placement loc size)
 mapped writable_byte (fun loc=>origin loc stack).
Definition output_initialized p(initial final:state) :=
 exists fuel es,record_path fuel p abi_layout(fst initial)=Some(fst final,es) /\
 forall loc k,0<=k<320 ->writes_at loc es(origin loc output+k).
