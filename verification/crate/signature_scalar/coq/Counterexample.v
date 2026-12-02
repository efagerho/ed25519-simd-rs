From ProofArithmetic Require Import Radix.
From Coq Require Import List ZArith.
From Machine.core Require Instr State.
From Machine.core.theory Require SymbolicRows SymbolicMasks.
From Curve25519 Require Import Scalar SignedRadix16.
From Ed25519Simd.SignatureScalar Require Import Program Audit Arithmetic Digits MutantCode MutantOrder.
Import ListNotations. Local Open Scope Z_scope.
Module R := SymbolicRows.
Module M := SymbolicMasks.

Local Notation ro := MutantOrder.address.
Local Notation pc := MutantCode.address.
(* A damaged carry uses K3 (initially clear) instead of K2. A damaged
   blend takes rejected word zero from itself instead of the bias. *)
Definition alter i := match mutation,i with
 | 1%nat, Instr.VBIN Instr.VPADDQ 1 2 false 1 (Instr.VReg 5) => Instr.VBIN Instr.VPADDQ 1 3 false 1 (Instr.VReg 5)
 | 2%nat, Instr.VPBLENDMQ 0 1 4 0 => Instr.VPBLENDMQ 0 1 0 0
 | _,_=>i end.
Definition damaged := map alter (block pc ro).
Example matches_mutated_elf : image_for damaged=Some MutantCode.symbol_bytes.
Proof. vm_compute;reflexivity. Qed.

(* One lane through the damaged comparison block, then the packing block
   over a core state whose every lane holds that lane's registers. *)
Definition literal_word bs off := State.read_le 8 (fun i=>nth (Z.to_nat i) bs 0) off.
Definition input := if Nat.eqb mutation 1 then 0x7777777777777778 else L.
Definition state := M.run 0%nat (fun a=>literal_word MutantOrder.symbol_bytes (a-ro)) (compare_pc pc) damaged
 (M.Lane (fun r=>qword_chunk input (r-8)%nat) (fun _=>false) 0).
Definition reference := State.State 0 (fun _=>0) (fun r _=>M.zmm state r) (fun _ _=>false) None None (fun _=>0).
Definition row_byte k := match R.stores output_state 0 with
 | Some v=>R.value reference (R.octet v k) | None=>0 end.
Example wrong_observation : match mutation with
 | O => input=L /\ M.mask state result_mask=true
 | S O => signed_byte (row_byte 16)<>digit input 16
 | _ => input=L /\ row_byte 0<>0
 end.
Proof. vm_compute;intuition discriminate. Qed.

Theorem mutated_public_contract_fails :
 ~signature_scalar_contract pc MutantCode.symbol_bytes ro MutantOrder.symbol_bytes.
Proof.
 intro C.
 lazymatch eval compute in mutation with
 | O => destruct (linked_order _ _ _ _ C) as [_ H];vm_compute in H;discriminate
 | _ => destruct (linked_code _ _ _ _ C) as [H _];
   apply (f_equal (option_map (fun xs=>nth changed_offset xs 0))) in H;
   vm_compute in H;discriminate
 end.
Qed.
