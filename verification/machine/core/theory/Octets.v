(* Little-endian conversion between the byte and qword views of a vector. *)
From Coq Require Import ZArith List Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Memory.
Local Open Scope Z_scope.

Definition pack f i n := le_value (map f (seq i n)).

Lemma pack_bound f i n :
 (forall k,(i<=k<i+n)%nat -> 0<=f k<256) -> 0<=pack f i n<256^Z.of_nat n.
Proof.
 revert i;induction n;intros i B;[cbn;lia|].
 change (0<=f i+256*pack f (S i) n<256^Z.of_nat(S n)).
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 pose proof (IHn (S i) ltac:(intros;apply B;lia));pose proof (B i ltac:(lia));lia.
Qed.

Lemma pack_ext f g i n : (forall k,(i<=k<i+n)%nat -> f k=g k) -> pack f i n=pack g i n.
Proof. intro H;unfold pack;f_equal;apply map_ext_in;intros k K;apply H,in_seq,K. Qed.

Lemma pack_at f i n k : (forall j,(i<=j<i+n)%nat -> 0<=f j<256) -> (k<n)%nat ->
 byte_of (pack f i n) (Z.of_nat k)=f (i+k)%nat.
Proof.
 revert i k;induction n;intros i [|k] B K;try lia;
   change (pack f i (S n)) with (f i+256*pack f (S i) n).
 - unfold byte_of;change (8*Z.of_nat 0) with 0;rewrite Z.pow_0_r,Z.div_1_r,Nat.add_0_r,Z.mul_comm,Z.mod_add,Z.mod_small;try lia;apply B;lia.
 - rewrite Nat2Z.inj_succ;replace (Z.succ (Z.of_nat k)) with (Z.of_nat k+1) by lia.
   rewrite byte_of_succ,Z.mul_comm,Z.div_add,Z.div_small by (try apply B;lia).
   rewrite Z.add_0_l;replace (i+S k)%nat with (S i+k)%nat by lia.
   apply IHn;[intros;apply B;lia|lia].
Qed.

Lemma pack_word w : word_of_bytes (fun k=>byte_of w (Z.of_nat k))=w64 w.
Proof.
  change (pack (fun k=>byte_of w (Z.of_nat k)) 0 8=w64 w).
  assert (H:forall n i,pack (fun k=>byte_of w (Z.of_nat k)) i n =
    (w / 256^Z.of_nat i) mod 256^Z.of_nat n).
  { induction n;intro i;[cbn;now rewrite Z.mod_1_r|].
    change (byte_of w (Z.of_nat i)+256*pack (fun k=>byte_of w (Z.of_nat k)) (S i) n=(w/256^Z.of_nat i) mod 256^Z.of_nat (S n)).
    rewrite IHn,!Nat2Z.inj_succ,!Z.pow_succ_r by lia.
    unfold byte_of;rewrite Z.pow_mul_r by lia;change (2^8) with 256.
    pose proof (Z.pow_pos_nonneg 256 (Z.of_nat i) ltac:(lia) ltac:(lia)).
    rewrite (Z.mul_comm 256 (256^Z.of_nat i)),<-Z.div_div by lia.
    rewrite Z.rem_mul_r by (try apply Z.pow_pos_nonneg;lia). ring. }
  rewrite H;change (w/1 mod 2^64=w64 w);now rewrite Z.div_1_r.
Qed.

Lemma byte_land a b i : 0<=i ->
 byte_of (Z.land a b) i=Z.land (byte_of a i) (byte_of b i).
Proof.
 intro I;unfold byte_of. rewrite <-!Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_land.
 change 256 with (2^8). rewrite <-!Z.land_ones by lia.
 apply Z.bits_inj;intro k;rewrite !Z.land_spec.
 repeat match goal with |- context[Z.testbit ?x k] => destruct (Z.testbit x k) end;reflexivity.
Qed.

Lemma byte_index i : (8*(i/8)+i mod 8=i)%nat.
Proof. pose proof (Nat.div_mod i 8 ltac:(lia));lia. Qed.
Lemma from_bytes_at f i : (forall k,(k<64)%nat -> 0<=f k<256) -> (i<64)%nat ->
 vbyte (from_bytes f) i=f i.
Proof.
 intros B I;unfold vbyte,from_bytes;change (byte_of (pack (fun k=>f (8*(i/8)+k)%nat) 0 8) (Z.of_nat (i mod 8))=f i).
 assert (J:(i/8<8)%nat) by (apply Nat.div_lt_upper_bound;lia).
 rewrite pack_at;[cbn [Nat.add];now rewrite byte_index|intros;apply B;lia|apply Nat.mod_upper_bound;lia].
Qed.

Lemma register_byte s dst f i : (forall k,(k<64)%nat -> 0<=f k<256) -> (i<64)%nat ->
 vbyte (lane (set_vec s dst (from_bytes f)) dst) i = f i.
Proof.
 intros B I;unfold vbyte at 1;rewrite lane_set_vec_same.
 rewrite w64_small.
 - exact (from_bytes_at _ _ B I).
 - change (0<=pack (fun k=>f (8*(i/8)+k)%nat) 0 8<256^Z.of_nat 8).
   apply pack_bound. intros k K. apply B.
   assert ((i/8)<8)%nat by (apply Nat.div_lt_upper_bound;lia). lia.
Qed.

Lemma vbyte_range v i : 0<=vbyte v i<256.
Proof. unfold vbyte,byte_of;apply Z.mod_pos_bound;lia. Qed.

Lemma read_le_split n m bytes base :
 read_le (n+m) bytes base = read_le n bytes base +
   256^Z.of_nat n * read_le m bytes (base+Z.of_nat n).
Proof.
 revert base;induction n as [|n IH];intro base.
 - cbn [Nat.add read_le Z.of_nat];rewrite Z.add_0_r;ring.
 - cbn [Nat.add read_le];rewrite IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   replace (base+1+Z.of_nat n) with (base+Z.succ (Z.of_nat n)) by lia;ring.
Qed.

Lemma load_as_pack s a n : forall i,
 load n s (a+Z.of_nat i)=pack (fun k=>byte s (a+Z.of_nat k)) i n.
Proof.
 induction n;intro i;[reflexivity|].
 change (byte s (a+Z.of_nat i)+256*load n s (a+Z.of_nat i+1)=byte s (a+Z.of_nat i)+256*pack (fun k=>byte s (a+Z.of_nat k)) (S i) n).
 replace (a+Z.of_nat i+1) with (a+Z.of_nat (S i)) by lia. now rewrite IHn.
Qed.

Lemma vload_byte s a i : vbyte (vload s a) i=byte s (a+Z.of_nat i).
Proof.
 unfold vbyte,vload. change 8 with (Z.of_nat 8) at 1. rewrite <- Nat2Z.inj_mul.
 rewrite load_as_pack,pack_at;[rewrite byte_index;reflexivity| |apply Nat.mod_upper_bound;lia].
 intros;unfold byte;apply Z.mod_pos_bound;lia.
Qed.

Lemma vbyte_at v j b : (b<8)%nat -> vbyte v (8*j+b)%nat=byte_of (v j) (Z.of_nat b).
Proof.
 intro B;unfold vbyte. replace ((8*j+b)/8)%nat with j by (apply Nat.div_unique with (r:=b);lia).
 replace ((8*j+b) mod 8)%nat with b by (apply Nat.mod_unique with (q:=j);lia);reflexivity.
Qed.

Lemma lane_from_bytes s r t z : (forall i,(i<64)%nat -> vbyte (lane s r) i=vbyte (lane t z) i) ->
 forall j,(j<8)%nat -> lane s r j=lane t z j.
Proof.
 intros Bytes j J. transitivity (word_of_bytes (fun b=>byte_of (lane s r j) (Z.of_nat b))).
 - rewrite pack_word;apply eq_sym,w64_idem.
 - transitivity (word_of_bytes (fun b=>byte_of (lane t z j) (Z.of_nat b))).
   + apply (pack_ext _ _ 0 8);intros b B;rewrite <-!vbyte_at by lia;apply Bytes;lia.
   + rewrite pack_word;apply w64_idem.
Qed.
