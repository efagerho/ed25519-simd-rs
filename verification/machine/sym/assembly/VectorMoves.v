(* Unmasked VEX/EVEX moves and permutations used by descriptor and
   point-table transposes. The core decoder reads them. *)
From Coq Require Import List ZArith Bool.
From Machine Require sym.assembly.ProgramLayout.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope Z_scope.

(* Each form is one core instruction; its bytes are the core encoder's. *)
Definition core_mem tuple base disp :=
  let b := ProgramLayout.gpr_nat base in Instr.Mem b None (Encode.disp_for tuple b disp).
Definition Output (src base:nat) (disp:Z) := Instr.VMOVstore false (core_mem 64 base disp) 0 src.
Definition Extract (src base:nat) (disp:Z) (high:bool) :=
  Instr.VEXTRACTI64X4 (core_mem 32 base disp) src (if high then 1 else 0).
Definition LowWord (src base:nat) (disp:Z) := Instr.VMOVQstore (core_mem 1 base disp) src.
(* An aligned 64-byte row: a store of [zmm] when [writing], else a load. *)
Definition Row (writing:bool) (zmm gpr:nat) (offset:Z) :=
 let a := core_mem 64 gpr offset in
 if writing then Instr.VMOVstore true a 0 zmm else Instr.VMOV true zmm 0 false (Instr.VMem a).
