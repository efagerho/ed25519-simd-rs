From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.Instructions sym.assembly.VectorMoves.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope Z_scope.

(* Each form is one core instruction; its bytes are the core encoder's. *)
Definition Or (d a b:nat) := Instr.VBIN Instr.VPORQ d 0 false a (Instr.VReg b).
Definition Permute2 (d idx b:nat) := Instr.VBIN Instr.VPERMT2Q d 0 false idx (Instr.VReg b).
Definition AlignedRip (d:nat) (disp:Z) := Instr.VMOV true d 0 false (Instr.VMem (Instr.RipRel disp)).
Definition SubRip (dst src:nat) (disp:Z) :=
 Instr.VBIN Instr.VPSUBQ dst 0 false src (Instr.VBcst (Instr.RipRel disp)).
Definition MemoryArithmetic (subtract:bool) (dst src base:nat) (disp:Z) :=
 Instr.VBIN (if subtract then Instr.VPSUBQ else Instr.VPADDQ) dst 0 false src
   (Instr.VMem (VectorMoves.core_mem 64 base disp)).
