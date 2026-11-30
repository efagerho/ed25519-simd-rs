From Coq Require Import List ZArith.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.WordSemantics sym.regions.FlatMemory core.theory.WriteTrace.
Import ListNotations. Local Open Scope Z_scope.

(* MOV [base + index], r8. *)
Record indexed_byte := IndexedByte { source : nat; base : nat; index : nat }.
Definition byte_store ip i s :=
 Store ip (word (regs s (base i)+regs s (index i))) 1
   (fun _ => regs s (source i) mod 256).
Definition byte_step ip i s :=
 let w:=byte_store ip i s in
 (with_words s (regs s) (commit (mem s) w), [w]).

(* The words used by caller_step for both implicit pushes. *)
Definition caller_stores slide ip op s : list store :=
 let slot:=word (regs s 4%nat-8) in
 match op with
 | Save r => [qword (word (slide+ip)) slot (regs s r)]
 | Invoke _ => [qword (word (slide+ip)) slot (slide+next_pc ip op)]
 | _ => [] end.

Theorem caller_store_memory slide ip op s :
 mem (snd (caller_step slide ip op s)) = replay (mem s) (caller_stores slide ip op s).
Proof. destruct op;reflexivity. Qed.
