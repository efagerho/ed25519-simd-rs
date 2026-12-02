(* Message bytes of one lane as the row loader reads them from the entry state. *)
From Coq Require Import List ZArith NArith Strings.Byte Bool Lia.
From Machine.core Require Import State.
From SHA512 Require Import Spec.
From Ed25519Simd.Sha512Challenge Require Import Output Loader.
From Ed25519Simd.Sha512Challenge Require Lanes.
Import ListNotations.
Local Open Scope nat_scope.

Definition length_at s j := Z.to_nat (message_length s j).
Definition pointer_at s j := load 8 s (reg s RCX + 8*Z.of_nat j)%Z.
Definition read_byte (m:Z->Z) a := low_byte (Z.to_N (m a)).
Definition byte_offset (p:Z) k := (p+Z.of_nat k)%Z.
Definition prefix_byte s j k :=
  if k <? 32 then read_byte (byte s) (byte_offset (reg s RSI + 32*Z.of_nat j) k)
  else read_byte (byte s) (byte_offset (reg s RDX + 32*Z.of_nat j) (k-32)).
Definition msg_bytes s j := input_bytes (byte s) (pointer_at s j) (length_at s j).

Lemma input_length m a n : length (input_bytes m a n)=n.
Proof. unfold input_bytes. now rewrite map_length,seq_length. Qed.
Lemma input_nth m a n i : i<n -> nth i (input_bytes m a n) x00=read_byte m (byte_offset a i).
Proof.
  intro I. unfold input_bytes. change (nth i (map (fun k=>read_byte m (byte_offset a k)) (seq 0 n)) x00 =
    read_byte m (byte_offset a i)).
  exact (Lanes.nth_seq_map (fun k=>read_byte m (byte_offset a k)) n i x00 I).
Qed.
Lemma message_at s j off i :
 64<=off -> marked (challenge_input s j) (off+i) = marked (msg_bytes s j) (off-64+i).
Proof.
 intro O. unfold marked. rewrite challenge_size. unfold msg_bytes. rewrite input_length.
 change (Z.to_nat (message_length s j)) with (length_at s j).
 destruct (Nat.ltb_spec (off+i) (64+length_at s j)),
          (Nat.ltb_spec (off-64+i) (length_at s j));try lia.
 - unfold challenge_input. rewrite !app_nth2, !input_length by (rewrite ?input_length;lia).
   f_equal; lia.
 - destruct (Nat.eqb_spec (off+i) (64+length_at s j)),
          (Nat.eqb_spec (off-64+i) (length_at s j));auto;lia.
Qed.
Lemma prefix_correct s j k : k<64 -> prefix_byte s j k = marked (challenge_input s j) k.
Proof.
 intro K. unfold prefix_byte,marked. rewrite challenge_size.
 rewrite (proj2 (Nat.ltb_lt k (64+Z.to_nat (message_length s j))) ltac:(lia)).
 unfold challenge_input. destruct (Nat.ltb_spec k 32).
 - rewrite app_nth1,input_nth by (rewrite ?input_length;lia). reflexivity.
 - rewrite app_nth2,input_length,app_nth1,input_nth by (rewrite ?input_length;lia). reflexivity.
Qed.
