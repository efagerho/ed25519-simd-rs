From Coq Require Import List ZArith Lia.
From Machine Require Import sym.regions.ByteMemory.
From Ed25519Simd.Decode Require HelperBytes.
Import ListNotations. Local Open Scope Z_scope.

Definition constant (i:nat) := nth i [19;2^51-1;(2^51-19)*1024;(2^51-1)*1024] 0.
Definition field_offset i := 0xde0+8*Z.of_nat i.
Lemma offsets i : (i<4)%nat -> 0<=field_offset i /\ field_offset i+8<=Z.of_nat(length HelperBytes.symbol_bytes).
Proof. intros I;unfold field_offset;change (Z.of_nat(length HelperBytes.symbol_bytes)) with 3656;lia. Qed.
Lemma literal_value i : (i<4)%nat ->
 read_word (fun x=>nth (Z.to_nat x) HelperBytes.symbol_bytes 0) (field_offset i)=constant i.
Proof. intros I;destruct i as [|[|[|[|i]]]];[vm_compute;reflexivity..|lia]. Qed.
