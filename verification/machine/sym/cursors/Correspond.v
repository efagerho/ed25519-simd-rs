(* Names shared by the proofs that relate the byte-level interpreter to the
   core. The interpreter decodes with the core decoder and steps on the
   core instruction, so both read the same instruction. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.StoreInstructions.
From Machine Require sym.assembly.ProgramLayout sym.cursors.ScalarBytes.
(* Imported last: unqualified names below are the core's. *)
From Machine.core Require Import Bits State Instr Encode Decode Step.
Import ListNotations.
Local Open Scope Z_scope.

Module L := ScalarBytes.

Notation gn := L.gn.

Lemma gn_gpr_nat b : (b < 16)%nat -> gn (ProgramLayout.gpr_nat b) = b.
Proof. intro B. do 16 (destruct b as [|b]; [reflexivity|]). lia. Qed.
