(* Recover a compression input word from the ordered bytes of its block. *)
From Coq Require Import List PeanoNat NArith Strings.Byte Lia.
From SHA512 Require Import Spec Facts.
Import ListNotations.

Lemma chunk_nth {A} n width (xs:list A) i : i<n ->
 nth i (chunks n width xs) []=firstn width (skipn (width*i) xs).
Proof.
 revert xs i;induction n as [|n IH];intros xs [|i] I;try lia.
 - cbn [chunks nth];now rewrite Nat.mul_0_r.
 - cbn [chunks nth];rewrite IH,skipn_skipn by lia;f_equal;f_equal;lia.
Qed.

Theorem block_word block i value : length block=128 -> i<16 -> (value<2^64)%N ->
 (forall b,b<8 -> nth (8*i+b) block x00=nth b (big_endian 8 value) x00) ->
 nth i (map read_big_endian (chunks 16 8 block)) 0%N=value.
Proof.
 intros Size I Range Bytes;change 0%N with (read_big_endian []).
 rewrite map_nth,chunk_nth by exact I.
 assert (Slice:firstn 8 (skipn (8*i) block)=big_endian 8 value).
 { apply nth_ext with (d:=x00) (d':=x00).
   - rewrite firstn_length,skipn_length,Size,big_endian_length;lia.
   - intros b B;rewrite firstn_length in B.
     rewrite nth_firstn,(proj2 (Nat.ltb_lt b 8) ltac:(lia)),nth_skipn;apply Bytes;lia. }
 rewrite Slice;apply read_big_endian_encode;exact Range.
Qed.

Lemma encoded_word_octet words r b : r<length words -> b<8 ->
 nth (8*r+b) (flat_map (big_endian 8) words) x00=nth b (big_endian 8 (nth r words 0%N)) x00.
Proof.
 revert r;induction words as [|w ws IH];intros [|r] R B;cbn [length] in R;try lia.
 - cbn [nth flat_map Nat.mul];rewrite app_nth1 by (rewrite big_endian_length;lia);reflexivity.
 - cbn [nth flat_map];rewrite app_nth2,big_endian_length by (rewrite big_endian_length;lia).
   replace (8*S r+b-8) with (8*r+b) by lia;apply IH;lia.
Qed.
