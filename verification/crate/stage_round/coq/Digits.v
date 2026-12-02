(* The table offsets the staging routine computes from its signed digits.
   Each legal digit byte is one of sixteen values, so the 32-bit arithmetic
   is checked for every legal input. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits.
From Curve25519 Require Import SignedRadix16.
Import ListNotations. Local Open Scope Z_scope.

Definition legal b := 0<=b<256 /\ -8<=signed_byte b<8.
Definition alphabet := map (fun i=>(Z.of_nat i-8) mod 256) (seq 0 16).
Lemma member b : legal b -> In b alphabet.
Proof.
 intros [B D];apply in_map_iff;exists (Z.to_nat (signed_byte b+8)).
 split;[|apply in_seq;lia]. rewrite Z2Nat.id by lia.
 replace (signed_byte b+8-8) with (signed_byte b) by ring.
 unfold signed_byte;destruct (b<?128);[apply Z.mod_small;lia|].
 replace (b-256) with (b+(-1)*256) by ring;rewrite Z.mod_add,Z.mod_small by lia;reflexivity.
Qed.

(* AND 15, XOR 7, IMUL 160 on the zero-extended key digit. *)
Definition key_index b := (w64 (Z.lxor (w64 (Z.land (w64 b) 15 mod 2^32)) 7 mod 2^32) * 160) mod 2^32.
Lemma key_offset b : legal b -> key_index b=160*(7-signed_byte b).
Proof.
 intro B;assert (H:forallb (fun x=>key_index x =? 160*(7-signed_byte x)) alphabet=true) by (vm_compute;reflexivity).
 apply Z.eqb_eq,(proj1 (forallb_forall _ _) H),member,B.
Qed.

(* The two base digits of a 16-bit word fold into one index below 273. *)
Definition base_index w :=
 (w64 (Z.lxor (w64 (Z.lor (w64 (Z.land (w64 w) 15 mod 2^32))
   (w64 (Z.land (w64 (Z.shiftr (w64 (w64 w mod 2^32) mod 2^32) 4 mod 2^32)) 240 mod 2^32)) mod 2^32)) 136 mod 2^32) * 120) mod 2^32.
Lemma base_offset lo hi : legal lo -> legal hi -> base_index (lo+256*hi)=120*(136+signed_byte lo+16*signed_byte hi).
Proof.
 intros L H;assert (E:forallb (fun x=>forallb (fun y=>base_index (x+256*y) =?
    120*(136+signed_byte x+16*signed_byte y)) alphabet) alphabet=true) by (vm_compute;reflexivity).
 apply (proj1 (forallb_forall _ _)) with (x:=lo) in E;[|apply member,L].
 apply Z.eqb_eq,(proj1 (forallb_forall _ _) E),member,H.
Qed.
