From Coq Require Import List ZArith Lia.
From Ed25519Simd.Sha512Challenge Require Import Image Audit ObjectBytes LiteralBytes.
From Ed25519Simd.Sha512Challenge Require CoreRows RowDispatch CoreTail RowLoader FastRows RowReturn MixedRows
 Frame Transpose CoreInitial CoreSetup CoreTranspose FirstBlock CoreFeed CoreCompression CoreRounds Stream LoopControl
 CorePublish Full Published NextBlock.
Local Open Scope Z_scope.

(* Discharge the finite layout checks against the ELF bytes. The data and
   mask proofs apply to arbitrary messages, registers and load addresses. *)
Local Lemma row_bodies : CoreRows.native ObjectBytes.symbol_bytes.
Proof.
 apply CoreRows.checked;intros kind j J;destruct kind;
   do 8 (destruct j;[repeat split;try apply Nat.leb_le;vm_compute;reflexivity|]);lia.
Qed.

Local Lemma message_rows : RowDispatch.native ObjectBytes.symbol_bytes.
Proof.
 apply RowDispatch.checked.
 - intros stage j J;destruct stage;do 8 (destruct j;[repeat split;try apply Nat.leb_le;vm_compute;reflexivity|]);lia.
 - intros j J;do 8 (destruct j;[split;[vm_compute;reflexivity|
     intros [];repeat split;try apply Nat.leb_le;vm_compute;reflexivity]|]);lia.
 - exact row_bodies.
 - apply CoreTail.checked;intros j J.
   do 8 (destruct j;[split;[apply Nat.leb_le|split];vm_compute;reflexivity|]);lia.
Qed.

Local Lemma row_loader : RowLoader.native ObjectBytes.symbol_bytes.
Proof.
 apply RowLoader.checked.
 - repeat split;try apply Nat.leb_le;vm_compute;reflexivity.
 - repeat split;try apply Nat.leb_le;vm_compute;reflexivity.
 - apply FastRows.checked;[|exact row_bodies]. intros j J.
     do 8 (destruct j;[repeat split;try apply Nat.leb_le;vm_compute;reflexivity|]);lia.
 - apply RowReturn.checked;[repeat split;try apply Nat.leb_le;vm_compute;reflexivity|].
     apply MixedRows.checked,message_rows.
Qed.

Local Lemma swap_literal : (64<=length LiteralBytes.symbol_bytes)%nat /\
 forall i,(i<64)%nat -> nth i LiteralBytes.symbol_bytes 0=Z.of_nat(Transpose.swap i).
Proof.
 split;[apply Nat.leb_le;vm_compute;reflexivity|].
 intros i I;do 64 (destruct i;[vm_compute;reflexivity|]);lia.
Qed.

Local Lemma initial : CoreInitial.native ObjectBytes.address ObjectBytes.symbol_bytes LiteralBytes.address LiteralBytes.symbol_bytes.
Proof.
 apply CoreInitial.checked.
   + apply CoreSetup.checked;repeat split;vm_compute;reflexivity || lia.
   + split;[apply Nat.leb_le;vm_compute;reflexivity|].
     intros i I;do 8 (destruct i;[repeat split;try apply Nat.leb_le;vm_compute;reflexivity|]);lia.
   + intros i I;do 8 (destruct i;[repeat split;try apply Nat.leb_le;vm_compute;reflexivity|]);lia.
   + repeat split;try apply Nat.leb_le;vm_compute;reflexivity.
Qed.

Local Lemma transposes : CoreTranspose.native ObjectBytes.address ObjectBytes.symbol_bytes LiteralBytes.address LiteralBytes.symbol_bytes.
Proof.
 apply CoreTranspose.checked.
   + intros first [->| ->];repeat split;try apply Nat.leb_le;vm_compute;reflexivity.
   + apply swap_literal.
   + apply swap_literal.
Qed.

Local Lemma block_sites : FirstBlock.link ObjectBytes.address ObjectBytes.symbol_bytes LiteralBytes.address.
Proof.
 split;[repeat split;try apply Nat.ltb_lt;vm_compute;reflexivity|].
 intros first [->| ->];vm_compute;reflexivity.
Qed.

Local Lemma first_block : FirstBlock.native ObjectBytes.address ObjectBytes.symbol_bytes LiteralBytes.address LiteralBytes.symbol_bytes.
Proof. apply FirstBlock.checked;[apply block_sites|reflexivity|apply initial|apply transposes|exact row_loader]. Qed.

Local Lemma feed_forward : CoreFeed.native ObjectBytes.address ObjectBytes.symbol_bytes LiteralBytes.address LiteralBytes.symbol_bytes.
Proof.
 apply CoreFeed.checked.
   2: { split;[apply Nat.leb_le|];vm_compute;reflexivity. }
   apply CoreCompression.checked.
   + apply CoreRounds.linked_checked;vm_compute;reflexivity.
   + split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
     split;[vm_compute;reflexivity|apply Nat.ltb_lt;vm_compute;reflexivity].
   + vm_compute;reflexivity.
Qed.

Local Lemma block_advance : Stream.advances ObjectBytes.address ObjectBytes.symbol_bytes LiteralBytes.address LiteralBytes.symbol_bytes.
Proof.
 apply Stream.advance;[reflexivity| | |exact feed_forward].
 - repeat split;try apply Nat.leb_le;vm_compute;reflexivity.
 - repeat split;try apply Nat.leb_le;vm_compute;reflexivity.
Qed.

Local Lemma controls : LoopControl.completed ObjectBytes.symbol_bytes /\ LoopControl.continuing ObjectBytes.symbol_bytes.
Proof.
 assert (Link:LoopControl.linked ObjectBytes.symbol_bytes)
     by (repeat split;try apply Nat.leb_le;vm_compute;reflexivity).
   split;[apply LoopControl.finished,Link|].
   apply LoopControl.next_block;[exact (proj1 Link)| |exact row_loader].
   repeat split;try apply Nat.leb_le;vm_compute;reflexivity.
Qed.

Local Lemma stores : CorePublish.native ObjectBytes.address ObjectBytes.symbol_bytes LiteralBytes.address LiteralBytes.symbol_bytes.
Proof.
 apply CorePublish.checked;[|apply swap_literal|apply swap_literal].
   split;[repeat split;try apply Nat.leb_le;vm_compute;reflexivity|].
   split;[repeat split;try apply Nat.leb_le;vm_compute;reflexivity|].
   split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|]].
   intros i I;do 8 (destruct i;[repeat split;try apply Nat.leb_le;vm_compute;reflexivity|]);lia.
Qed.

Theorem component_checks :
 component_facts ObjectBytes.address ObjectBytes.symbol_bytes LiteralBytes.address LiteralBytes.symbol_bytes.
Proof.
 constructor;[vm_compute;reflexivity|exact Frame.offset_fits|exact message_rows|exact row_loader|
   exact controls|exact transposes|exact stores|exact feed_forward].
Qed.

Theorem assembled_sha512_challenge_correct :
 sha512_contract ObjectBytes.address ObjectBytes.symbol_bytes LiteralBytes.address LiteralBytes.symbol_bytes.
Proof.
 constructor;[vm_compute;reflexivity|vm_compute;reflexivity|].
 destruct controls as [Finish Continue].
 apply Full.complete;[exact first_block|exact block_advance| | |exact Finish].
 - apply Published.publish;[reflexivity|exact stores].
 - apply NextBlock.reload;[reflexivity|exact block_sites|exact transposes|exact row_loader|exact Continue].
Qed.
