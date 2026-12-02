(* A changed VSHUFI64X2 immediate sends bytes from a different input
   word to a final lane. Check the public byte equation on the core. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Program Permissions.
From Ed25519Simd.Sha512Challenge Require Import Audit.
From Ed25519Simd.Sha512Challenge Require CoreTranspose CoreTail Transpose.
From Mutations Require Import ShaImage.
Module Guard:=Machine.core.Access.
Local Open Scope Z_scope.

Definition initial:=State (pc+Z.of_nat(CoreTranspose.start 0)) (fun _=>0)
 (fun r j=>Z.of_nat(8*r+j)) (fun _ _=>false) None None image.

(* The changed quarter shuffle routes byte 66 into the slot for byte 64. *)
Example wrong_byte : option_map (fun t=>vbyte (lane t 0%nat) 7%nat)
 (Guard.run (Guard.Permissions (within pc (Z.of_nat(length code))) (within ro 64))
 CoreTail.no_stores (length(Transpose.transpose 0)) initial)=Some 66.
Proof. vm_compute;reflexivity. Qed.

Local Opaque Guard.run.

Lemma byte_verdict base text table data s :
 loaded s base text -> 0<=base -> base+Z.of_nat(length text)<=2^64 ->
 0<=table -> table+64<=2^64 -> table mod 64=0 -> loaded s table data ->
 rip s=w64(base+Z.of_nat(CoreTranspose.start 0)) -> vbyte (lane s 8%nat) 0%nat=64 ->
 option_map (fun t=>vbyte (lane t 0%nat) 7%nat)
   (Guard.run (Guard.Permissions (within base (Z.of_nat(length text))) (within table 64))
     CoreTail.no_stores (length(Transpose.transpose 0)) s)=Some 66 ->
 ~component_facts base text table data.
Proof.
 intros M Lo Hi Low High A L IP Original Different C.
 pose proof (transpose_rows _ _ _ _ C 0 0%nat s) as Rows;rewrite !Z.add_0_l in Rows.
 destruct (Rows (or_introl eq_refl) M Lo Hi Low High A L IP) as [t [Run [_ [_ [_ Bytes]]]]].
 rewrite Run in Different. specialize (Bytes 0%nat 0%nat 7%nat ltac:(lia) ltac:(lia) ltac:(lia)).
 change (vbyte (lane t 0%nat) 7%nat=vbyte (lane s 8%nat) 0%nat) in Bytes.
 change (Some (vbyte (lane t 0%nat) 7%nat)=Some 66) in Different.
 rewrite Bytes,Original in Different;discriminate.
Qed.

Theorem rejected_by_transposed_bytes : ~component_facts pc code ro literal.
Proof.
 destruct (mapped initial octet) as [M L]. apply (byte_verdict _ _ _ _ initial);try assumption.
 - vm_compute;discriminate.
 - vm_compute;discriminate.
 - vm_compute;discriminate.
 - vm_compute;discriminate.
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - exact wrong_byte.
Qed.
