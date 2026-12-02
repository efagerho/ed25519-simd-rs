From Curve25519 Require Import SignedRadix16.
From Coq Require Import List ZArith Lia.
From Machine.core Require Bits Instr State.
From Machine.core.theory Require Import SymbolicRows.
From Ed25519Simd.Scalar Require ObjectBytes.
From Ed25519Simd.Radix16 Require Import LinkedBytes.
From Ed25519Simd.Radix16 Require Import Program Audit MutantBytes.
Import ListNotations. Local Open Scope Z_scope.

Fixpoint corrupt (code:list Instr.instr) : list Instr.instr := match code with
| []=>[]
| Instr.VSHIFT false 6 0 52 :: rest => if Nat.eqb mutation 0 then ShiftQ false 6 0 53 :: rest
                                else ShiftQ false 6 0 52 :: corrupt rest
| Instr.VSHUFI64X2 2 0 1 0x88 :: rest => if Nat.eqb mutation 1 then Shuffle 2 0 1 0x89 :: rest
                                else Shuffle 2 0 1 0x88 :: corrupt rest
| h::rest=>h::corrupt rest end.
Definition damaged := corrupt tail.
Definition dest := if Nat.eqb mutation 2 then reducer_pc+1 else reducer_pc.
Example mutated_listing_matches : wrapper wrapper_pc dest damaged = Some MutantBytes.symbol_bytes.
Proof. vm_compute;reflexivity. Qed.

(* Canonical reducer outputs. Lane 0 generates a carry across bit 64,
   and lane 2 has a different first digit. The damaged tail's first digit row
   is evaluated on a core state holding them at RDI=0. *)
Definition limbs (i:Z) := if i=?0 then 2^52-1 else if i=?8 then 0x777 else if i=?2 then 2 else 0.
Definition sample := State.State 0 (fun _=>0) (fun _ _=>0) (fun _ _=>false) None None
 (fun addr=>Bits.byte_of (limbs (addr/8)) (addr mod 8)).
Definition computed k := match stores (run damaged) 0 with
 | Some v=>value sample (octet v k) | None=>0 end.
Definition wrong_digit k := signed_byte (computed k) <> digit (2^52-1+2^52*0x777) k.
Example observable_failure :
 match mutation with O=>wrong_digit 16 | S O=>wrong_digit 0 | _=>dest<>reducer_pc end.
Proof. vm_compute;discriminate. Qed.

Theorem mutated_public_contract_fails :
 ~ digest_contract wrapper_pc MutantBytes.symbol_bytes reducer_pc Ed25519Simd.Scalar.ObjectBytes.symbol_bytes.
Proof. intro C;pose proof (wrapper_binding _ _ _ _ C) as Match;vm_compute in Match;discriminate. Qed.
