(* The linked pow2 certificate used by the decoder, and the first
   instruction executed from its physical return address. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Decode Step.
From Machine.core.theory Require Import Program Basics.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Decode Require DecoderBytes Object.
From Ed25519Simd.VerifyBatch Require DecoderFrame.
Local Open Scope Z_scope.

Definition certified_power := Decode.Audit.linked_pow2 _ _ _ _ _ _ Decode.Object.assembled_decode_correct.

Definition decoder := DecoderBytes.address.
Definition reload := VPBROADCASTQm 28 (RipRel (DecoderFrame.at_literal 0-(decoder+136))).

Lemma resume_bytes : Decode.decode (skipn 126 DecoderBytes.symbol_bytes) = Some (10%nat,reload).
Proof. vm_compute; reflexivity. Qed.

Definition reloaded bias back := with_pc
 (set_vec back 28 (fun _=>load 8 back (w64 (bias+DecoderFrame.at_literal 0)))) (bias+decoder+126+10).

Definition reload_permissions bias:=Machine.core.Access.Permissions
 (Permissions.within (bias+decoder) (Z.of_nat(length DecoderBytes.symbol_bytes)))
 (Permissions.within (bias+DecoderFrame.at_literal 0) 8).

Lemma reload_step pol bias s : 0<=bias+decoder -> bias+decoder+Z.of_nat(length DecoderBytes.symbol_bytes)<=2^64 ->
 0<=bias+DecoderFrame.at_literal 0 -> bias+DecoderFrame.at_literal 0+8<=2^64 ->
 Machine.core.theory.Program.loaded s (bias+decoder) DecoderBytes.symbol_bytes ->
 rip s=bias+decoder+126 -> Machine.core.Access.step (reload_permissions bias) pol s=Some(reloaded bias s).
Proof.
 intros Lo Hi Lit End Image PC.
 assert (Addr:bias+decoder+126+Z.of_nat 10+(DecoderFrame.at_literal 0-(decoder+136))=bias+DecoderFrame.at_literal 0) by ring.
 unfold reload_permissions;rewrite (Permissions.in_image _ _ _ _ _ 126 _ _ Lo Hi Image PC resume_bytes ltac:(lia)),PC.
 - unfold reload,reloaded;cbn [exec ea];now rewrite Addr.
 - rewrite PC;cbn [Machine.core.Access.operand_reads reload ea forallb].
   rewrite Addr,w64_small by lia;apply andb_true_iff;split;[|reflexivity].
   eapply Permissions.span_within;cbn [Z.of_nat];lia.
Qed.
