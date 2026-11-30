(* Unmasked VEX/EVEX moves and permutations used by descriptor and
   point-table transposes. The core decoder reads them. *)
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.IndexedLoad.
From Machine Require sym.assembly.ProgramLayout.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope Z_scope.

Inductive operation :=
| Input (i:IndexedLoad.instruction)
| Output (src base:nat) (disp:Z)
| Extract (src base:nat) (disp:Z) (high:bool)
| LowWord (src base:nat) (disp:Z).

(* Each operation is one core instruction; its bytes are the core encoder's. *)
Definition core_mem tuple base disp :=
  let b := ProgramLayout.gpr_nat base in Instr.Mem b None (Encode.disp_for tuple b disp).
Definition core_of op : list Instr.instr := match op with
 | Input i=>IndexedLoad.core_of i
 | Output src base disp=>[Instr.VMOVstore false (core_mem 64 base disp) 0 src]
 | Extract src base disp hi=>[Instr.VEXTRACTI64X4 (core_mem 32 base disp) src (if hi then 1 else 0)]
 | LowWord src base disp=>[Instr.VMOVQstore (core_mem 1 base disp) src] end.
Definition encoding op := flat_map Encode.encode (core_of op).

Record aligned_row := Row { writing:bool; zmm:nat; gpr:nat; offset:Z }.
Definition row_instr i :=
 let a := core_mem 64 (gpr i) (offset i) in
 if writing i then Instr.VMOVstore true a 0 (zmm i) else Instr.VMOV true (zmm i) 0 false (Instr.VMem a).
Definition row_encoding i := Encode.encode (row_instr i).
