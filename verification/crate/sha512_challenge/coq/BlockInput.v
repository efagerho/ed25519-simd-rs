(* Relate the actual sixteen input registers to the words consumed by
   reference SHA-512 compression, for any lane and any block number. *)
From Coq Require Import List ZArith NArith Bool Lia Strings.Byte.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Memory Octets.
From SHA512 Require Spec Facts LengthTrailer BlockWords.
From Ed25519Simd.Sha512Challenge Require Padding Loader Lanes Block CoreRounds.
Local Open Scope Z_scope.

Lemma word_octet value b : 0<=value -> (b<8)%nat ->
 Spec.low_byte (Z.to_N (byte_of value (Z.of_nat (7-b))))=nth b (Spec.big_endian 8 (Z.to_N value)) x00.
Proof.
 intros V B;rewrite LengthTrailer.encode_byte by exact B.
 unfold byte_of;rewrite Z.pow_mul_r by lia;change (2^8) with 256.
 assert (Power:0<256^Z.of_nat(7-b)) by (apply Z.pow_pos_nonneg;lia).
 rewrite Z2N.inj_mod,Z2N.inj_div,Z2N.inj_pow by (try apply Z.div_pos;lia).
 change (Z.to_N 256) with 256%N;rewrite <-nat_N_Z,N2Z.id.
 unfold Spec.low_byte;now rewrite N.mod_mod by discriminate.
Qed.
Definition marked_words msgs block s:=forall w j b,(w<16)%nat -> (j<8)%nat -> (b<8)%nat ->
 Spec.low_byte (Z.to_N (vbyte (lane s w) (8*j+b)%nat))=Loader.marked (msgs j) (128*block+8*w+7-b)%nat.
Definition metadata msgs s:=forall j,(j<8)%nat ->
 Padding.field s 640 j=Z.of_nat(Loader.last_block (msgs j)) /\
 (Spec.big_endian 8 (Z.to_N(Padding.field s 512 j))++Spec.big_endian 8 (Z.to_N(Padding.field s 576 j)))%list=
 LengthTrailer.trailer (msgs j).

Section Block.
Variables (msgs:nat->list Byte.byte) (block:nat) (s t:state).
Hypotheses (sizes:forall j,(j<8)%nat -> (64<=length(msgs j))%nat)
 (count:reg s RSI=Z.of_nat block) (fields:metadata msgs s) (words:marked_words msgs block s)
 (result:Padding.result s t).
Lemma compare j : (j<8)%nat -> Padding.finished s j=(block=?Loader.last_block(msgs j))%nat /\
 Padding.continuing s j=(block<?Loader.last_block(msgs j))%nat.
Proof.
 intros J;unfold Padding.finished,Padding.continuing;rewrite count,(proj1(fields j J));split.
 - destruct (Nat.eqb_spec block (Loader.last_block(msgs j)));[subst;apply Z.eqb_refl|apply Z.eqb_neq;lia].
 - destruct (Nat.ltb_spec block (Loader.last_block(msgs j)));[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Lemma masks j : kbit t 4 j=(j<?8)%nat && (block=?Loader.last_block(msgs j))%nat /\
 kbit t 5 j=(j<?8)%nat && (block<?Loader.last_block(msgs j))%nat.
Proof.
 destruct result as [_ [_ [Masks _]]];destruct (Masks j) as [A B];rewrite A,B.
 destruct (Nat.ltb_spec j 8);[now rewrite (proj1(compare j H)),(proj2(compare j H))|split;reflexivity].
Qed.

Lemma octet w j b : (w<16)%nat -> (j<8)%nat -> (b<8)%nat ->
 Spec.low_byte (Z.to_N(vbyte (lane t w) (8*j+(7-b))%nat))=Loader.octet (msgs j) block (8*w+b).
Proof.
 intros W J B;destruct result as [_ [_ [_ Lanes]]].
 pose proof (words w j (7-b)%nat W J ltac:(lia)) as In.
 rewrite vbyte_at in In by lia;replace (128*block+8*w+7-(7-b))%nat with (128*block+(8*w+b))%nat in In by lia.
 rewrite vbyte_at,Lanes by lia;unfold Padding.padded,Loader.octet;rewrite (proj1(compare j J)).
 pose proof (proj2(fields j J)) as Tail.
 destruct (Nat.eqb_spec block (Loader.last_block(msgs j))) as [Fin|Live].
 - cbn [andb];destruct (Nat.eq_dec w 14) as [->|A].
   + change (14=?14)%nat with true;cbn [andb];rewrite (proj2 (Nat.leb_le 112 (8*14+b)) ltac:(lia)).
     rewrite <-Tail,app_nth1 by (rewrite Facts.big_endian_length;lia).
     replace (8*14+b-112)%nat with b by lia;apply word_octet;[apply load8_range|exact B].
   + rewrite (proj2 (Nat.eqb_neq _ _) A);cbn [andb];destruct (Nat.eq_dec w 15) as [->|D].
     * change (15=?15)%nat with true;cbn [andb];rewrite (proj2 (Nat.leb_le 112 (8*15+b)) ltac:(lia)).
       rewrite <-Tail,app_nth2,Facts.big_endian_length by (rewrite Facts.big_endian_length;lia).
       replace (8*15+b-112-8)%nat with b by lia;apply word_octet;[apply load8_range|exact B].
     * rewrite (proj2 (Nat.eqb_neq _ _) D),(proj2 (Nat.leb_gt 112 (8*w+b)) ltac:(lia)).
       rewrite Loader.load_correct by (apply sizes,J);exact In.
 - rewrite !andb_false_r;cbn [andb];rewrite Loader.load_correct by (apply sizes,J);exact In.
Qed.

Theorem parsed w j : (w<16)%nat -> (j<8)%nat ->
 CoreRounds.input t j w=nth w (Block.first_words (Loader.load_block (msgs j) block)) 0%N.
Proof.
 intros W J;symmetry;apply BlockWords.block_word;[unfold Loader.load_block;now rewrite map_length,seq_length|exact W| |].
 - unfold CoreRounds.input;apply (proj2(N2Z.inj_lt _ _));rewrite Z2N.id by (apply w64_range);apply w64_range.
 - intros b B;unfold Loader.load_block;rewrite Lanes.nth_seq_map by lia.
   rewrite <-(octet w j b W J B),vbyte_at by lia;apply word_octet;[apply w64_range|exact B].
Qed.
End Block.
