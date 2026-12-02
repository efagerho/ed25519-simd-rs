From ProofArithmetic Require Import Radix.
(* Every one of the 512 stored bytes is the signed digit expression of its
   lane and position, computed by evaluating the packing block symbolically
   over the lanes of ZMM0..3. *)
From Curve25519 Require Import SignedRadix16.
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import SymbolicRows.
From Ed25519Simd.SignatureScalar Require Import Program Arithmetic.
From Ed25519Simd Require Import Radix16Rows.
Import ListNotations. Local Open Scope Z_scope.

(* The listing stores, at byte [k] of row [j], the digit expression of lane
   [j] over the incoming words ZMM0..3. *)
Definition output_state := run write_digits.
Definition check lane k := match stores output_state lane with
 | Some v=>expr_beq (octet v k) (digit_expr Initial lane k) | None=>false end.
Local Lemma checked : forallb (fun j=>forallb (check j) (seq 0 64)) (seq 0 8)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma routed lane k : (lane<8)%nat -> (k<64)%nat ->
 exists v,stores output_state lane=Some v /\ octet v k=digit_expr Initial lane k.
Proof.
 intros L K; pose proof checked as C.
 apply (proj1 (forallb_forall _ _)) with (x:=lane) in C; [|apply in_seq;lia].
 apply (proj1 (forallb_forall _ _)) with (x:=k) in C; [|apply in_seq;lia].
 unfold check in C;destruct(stores output_state lane)as[v|];[|discriminate].
 exists v;split;[reflexivity|now apply internal_expr_dec_bl].
Qed.

(* After the block, byte [k] of row [j] is digit [k] of [x] when ZMM0..3 of
   the reference state hold the chunks of [x] plus the bias in lane [j]. *)
Lemma row_digit e t x j k : agrees 8 e output_state t -> (j<8)%nat -> (k<64)%nat ->
 (forall i,(i<4)%nat -> lane e i j=qword_chunk (x+bias 64) i) ->
 signed_byte (byte t (reg e RDI+64*Z.of_nat j+Z.of_nat k))=digit x k.
Proof.
 intros A J K Words. destruct (routed j k J K) as [v [Store Byte]].
 change (reg e RDI+64*Z.of_nat j+Z.of_nat k) with (addr e j+Z.of_nat k).
 rewrite (stored_byte 8 e output_state t j v k A J K Store),Byte.
 rewrite (routed_digit e Initial x j k K Words).
 apply signed_encoding,digit_range.
Qed.
