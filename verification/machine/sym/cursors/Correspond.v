(* Which instruction of the byte-level interpreter each core instruction
   stands for. The interpreter decodes with the core decoder and executes
   [ScalarBytes.lower] of the result, so both read the same instruction. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.StoreInstructions.
From Machine Require sym.assembly.ProgramLayout sym.assembly.IndexedLoad sym.assembly.VectorMoves sym.assembly.QwordRegister sym.cursors.ScalarBytes.
(* Imported last: unqualified names below are the core's. *)
From Machine.core Require Import Bits State Instr Encode Decode Step.
Import ListNotations.
Local Open Scope Z_scope.

Module L := ScalarBytes.

Notation gn := L.gn.
Notation laddr := L.laddr.

Lemma gn_gpr_nat b : (b < 16)%nat -> gn (ProgramLayout.gpr_nat b) = b.
Proof. intro B. do 16 (destruct b as [|b]; [reflexivity|]). lia. Qed.
