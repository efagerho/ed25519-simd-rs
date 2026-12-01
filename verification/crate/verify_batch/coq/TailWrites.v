From Coq Require Import List ZArith Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.ScalarBytes sym.cursors.LinkedCalls sym.cursors.WordSemantics
 sym.regions.WordBounds core.theory.WriteTrace sym.regions.FlatMemory.
From Machine Require sym.cursors.MappedFetch.
From Ed25519Simd.VerifyBatch Require Import Image Rows Return Prologue.
From Machine Require sym.cursors.InstructionRoute.
Import ListNotations. Local Open Scope Z_scope.

(* The counter in ECX advances by 40 until eight complete descriptors have
   been written. RSI and its source bytes can take arbitrary values here. *)
Definition listing : list (Z*nat*Instr.instr) :=
 ltac:(InstructionRoute.decoded_lines (skipn (Z.to_nat (Image.offset Pad)) Image.local_code) 0%nat 10%nat).
Definition bound text := Forall (fun '(a,n,i)=>
 ScalarBytes.decode (skipn (Z.to_nat (offset Pad+a)) text)=Some(n,i)) listing.
Definition caller_registers e s := regs s 4%nat=Rows.frame e /\ Prologue.context_registers e s.
