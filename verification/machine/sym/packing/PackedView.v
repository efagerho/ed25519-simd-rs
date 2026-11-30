(* The delayed byte and qword expressions denote the two views of one
   little-endian vector. This includes byte-built vectors subsequently used
   as qwords, and qword-built vectors subsequently stored as bytes. *)
From Coq Require Import ZArith List Lia.
From Machine Require Import sym.packing.Packed sym.packing.PackedRegisterWords sym.regions.ByteMemory.
From Machine.core Require Import Bits Step.
From Machine.core.theory Require Import Basics Octets.
Local Open Scope Z_scope.

Lemma join_pack e f n i : (n<=8)%nat ->
 (forall k,(i<=k<i+n)%nat -> octet (value e (f k))) ->
 value e (join f i n)=pack (fun k=>value e (f k)) i n.
Proof.
 revert i;induction n;intros i N B;[reflexivity|].
 cbn [join value]. unfold Bits.vpaddq,Bits.vpsllq.
 rewrite !low64_w64, IHn by (try lia;intros;apply B;lia).
 rewrite Z.shiftl_mul_pow2 by lia.
 change (2^Z.of_nat 8) with 256.
 pose proof (pack_bound (fun k=>value e (f k)) (S i) n ltac:(intros;apply B;lia)) as Tail.
 pose proof (B i ltac:(lia)) as Head. unfold octet in Head.
 assert (256^Z.of_nat n<=256^7) by (apply Z.pow_le_mono_r;lia).
 rewrite (w64_small (_*256)),w64_small by (change (2^64) with (256*256^7);lia).
 change (value e (f i)+pack (fun k=>value e (f k)) (S i) n*256 =
   value e (f i)+256*pack (fun k=>value e (f k)) (S i) n);ring.
Qed.

Lemma lane_index j k : (k<8)%nat -> ((8*j+k)/8=j /\ (8*j+k) mod 8=k)%nat.
Proof.
 intro K;replace (8*j+k)%nat with (k+j*8)%nat by lia.
 rewrite Nat.div_add,Nat.mod_add,Nat.div_small,Nat.mod_small by lia;lia.
Qed.

Lemma octet_at e v i : bounded e v -> (i<64)%nat ->
 vbyte (fun j=>value e (qword v j)) i=value e (Packed.byte v i).
Proof.
 intros B I;destruct v as [f|f];[reflexivity|]. unfold vbyte.
 cbn [qword Packed.byte]. assert (J:(i/8<8)%nat) by (apply Nat.div_lt_upper_bound;lia).
 rewrite join_pack by (try lia;intros;apply B;lia). rewrite pack_at,byte_index;try reflexivity.
 - intros;apply B;lia.
 - apply Nat.mod_upper_bound;lia.
Qed.

Lemma match_qword e v (f:nat->Z) j : bounded e v -> (j<8)%nat ->
 (forall i,(8*j<=i<8*j+8)%nat -> vbyte f i=value e (Packed.byte v i)) ->
 w64(f j)=value e (qword v j).
Proof.
 intros B J E. rewrite <-pack_word.
 transitivity (word_of_bytes (fun k=>byte_of (value e (qword v j)) (Z.of_nat k))).
 - change (pack (fun k=>byte_of (f j) (Z.of_nat k)) 0 8=pack (fun k=>byte_of (value e (qword v j)) (Z.of_nat k)) 0 8). apply pack_ext. intros k K.
   assert (K':(k<8)%nat) by lia. destruct (lane_index j k K') as [D M].
   specialize (E (8*j+k)%nat ltac:(lia)).
   rewrite <-octet_at in E by (try exact B;lia). unfold vbyte in E. now rewrite D,M in E.
 - rewrite pack_word,w64_small;[reflexivity|apply qword_ok;assumption].
Qed.
