From Coq Require Import List ZArith.
From Machine.core Require Instr.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.WordSemantics sym.regions.FlatMemory core.theory.WriteTrace.
Import ListNotations. Local Open Scope Z_scope.

(* MOV [base + index], r8. *)
Definition byte_store ip source base index s :=
 Store ip (word (regs s base+regs s index)) 1 (fun _ => regs s source mod 256).

(* The words used by caller_step for both implicit pushes. *)
Definition caller_stores slide ip (op:command) s : list store :=
 let slot:=word (regs s 4%nat-8) in
 match op ip with
 | Instr.PUSH r => [qword (word (slide+ip)) slot (regs s (gn r))]
 | Instr.CALL _ => [qword (word (slide+ip)) slot (slide+next_pc ip op)]
 | _ => [] end.
