From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.Instructions sym.assembly.VectorMoves.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope Z_scope.

Inductive op := Alu (i:instruction) | Or (d a b:nat) | Permute2 (d idx b:nat) |
 AlignedRip (d:nat) (disp:Z) | SubRip (dst src:nat) (disp:Z)
 | MemoryArithmetic (subtract:bool) (dst src base:nat) (disp:Z).
(* Each operation is one core instruction; its bytes are the core encoder's. *)
Definition core_of op : list Instr.instr := match op with
 | Alu i=>match Instructions.to_core i with Some c=>[c] | None=>[] end
 | Or d a b=>[Instr.VBIN Instr.VPORQ d 0 false a (Instr.VReg b)]
 | Permute2 d idx b=>[Instr.VBIN Instr.VPERMT2Q d 0 false idx (Instr.VReg b)]
 | AlignedRip d disp=>[Instr.VMOV true d 0 false (Instr.VMem (Instr.RipRel disp))]
 | SubRip d a disp=>[Instr.VBIN Instr.VPSUBQ d 0 false a (Instr.VBcst (Instr.RipRel disp))]
 | MemoryArithmetic sub d a b disp=>
   [Instr.VBIN (if sub then Instr.VPSUBQ else Instr.VPADDQ) d 0 false a (Instr.VMem (VectorMoves.core_mem 64 b disp))] end.
Definition encoding op := flat_map Encode.encode (core_of op).
