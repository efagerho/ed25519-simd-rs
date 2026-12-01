(* Observations of packed bits used by opmask instructions and VPTERNLOGQ. *)
From Coq Require Import ZArith Bool Lia.
From Machine.core Require Import Bits.
Local Open Scope Z_scope.

Lemma shr_range x n : 0<=x<2^64 -> 0<=n -> 0<=Z.shiftr x n<2^64.
Proof.
 intros X N;rewrite Z.shiftr_div_pow2 by lia.
 assert (0<2^n) by (apply Z.pow_pos_nonneg;lia).
 split;[apply Z.div_pos;lia|eapply Z.le_lt_trans;[apply Z.div_le_upper_bound with (q:=x);nia|lia]].
Qed.

Lemma pack_bits_ext n f g : (forall j,(j<n)%nat -> f j=g j) -> pack_bits n f=pack_bits n g.
Proof.
 induction n as [|n IH];intro E;[reflexivity|]. cbn [pack_bits].
 rewrite IH by (intros;apply E;lia). now rewrite E by lia.
Qed.

Lemma bits_value_ext n f g : (forall j,(j<n)%nat -> f j=g j) -> bits_value n f=bits_value n g.
Proof. intro E;apply pack_bits_ext;intros j J;now rewrite E. Qed.

Lemma zero_extended n m f : (forall j,(n<=j)%nat -> f j=false) ->
 bits_value (m+n) f=bits_value n f.
Proof.
 intro H;induction m as [|m IH];[reflexivity|].
 change (bits_value (m+n) f+b2z (f (m+n)%nat)*2^Z.of_nat(m+n)=bits_value n f).
 rewrite IH,H by lia;cbn [b2z];ring.
Qed.

Lemma above_word x n k : 0<=x<2^n -> 0<=n<=k -> Z.testbit x k=false.
Proof.
 intros Range Order. apply Z.testbit_false;[lia|]. rewrite Z.div_small;[reflexivity|].
 split;[lia|]. eapply Z.lt_le_trans;[exact (proj2 Range)|]. apply Z.pow_le_mono_r;lia.
Qed.

Lemma bits_value_spec n f : 0<=bits_value n f<2^Z.of_nat n /\
 forall j,(j<n)%nat -> Z.testbit (bits_value n f) (Z.of_nat j)=f j.
Proof.
 induction n as [|n [Range Bits]];[cbn;split;lia|].
 cbn [bits_value pack_bits]. fold (bits_value n f). rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 destruct (f n) eqn:F;cbn [b2z];rewrite ?Z.mul_0_l,?Z.mul_1_l,?Z.add_0_r.
 - split;[lia|]. intros j J. destruct (Nat.eq_dec j n) as [->|Ne].
   + rewrite F. apply Z.testbit_true;[lia|].
     replace (bits_value n f + 2^Z.of_nat n) with (1*2^Z.of_nat n+bits_value n f) by ring.
     rewrite Z.div_add_l,Z.div_small by lia;reflexivity.
   + rewrite <- (Z.mod_pow2_bits_low _ (Z.of_nat n)) by lia.
     replace (bits_value n f+2^Z.of_nat n) with (bits_value n f+1*2^Z.of_nat n) by ring.
     rewrite Z.mod_add,Z.mod_small by lia;apply Bits;lia.
 - split;[lia|]. intros j J;destruct (Nat.eq_dec j n) as [->|Ne];[rewrite F;apply (above_word _ _ _ Range);lia|apply Bits;lia].
Qed.

Lemma bits_value_zero n f : bits_value n f=0 <-> forall j,(j<n)%nat -> f j=false.
Proof.
 split.
 - intros Zero j J. pose proof (proj2 (bits_value_spec n f) j J) as Bit.
   rewrite Zero,Z.bits_0 in Bit;now symmetry.
 - intro All. transitivity (bits_value n (fun _=>false));[apply bits_value_ext,All|].
   induction n;[reflexivity|change (bits_value n (fun _=>false)+0*2^Z.of_nat n=0);rewrite Z.mul_0_l,Z.add_0_r;apply IHn;intros;apply All;lia].
Qed.


(* A bounded nonzero word has a highest set bit. Apply this directly to the
   mathematical predicate represented by a lane mask. *)
Lemma nonzero_lanes n x (enabled:nat->Prop) : 0<=x<2^Z.of_nat n ->
 (forall j,(j<n)%nat -> (Z.testbit x (Z.of_nat j)=true <-> enabled j)) ->
 (x<>0 <-> exists j,(j<n)%nat /\ enabled j).
Proof.
 intros Range Lane;split.
 - intro On;assert (Pos:0<x) by lia.
   pose proof (Z.log2_nonneg x);pose proof (proj1(Z.log2_lt_pow2 _ _ Pos) (proj2 Range)).
   exists (Z.to_nat (Z.log2 x));split;[lia|]. apply Lane;[lia|].
   rewrite Z2Nat.id by lia;apply Z.bit_log2,Pos.
 - intros (j & Bound & On) Zero;apply Lane in On;[rewrite Zero,Z.bits_0 in On;discriminate|exact Bound].
Qed.

(* Place a signed or unsigned high word above a bounded low word. *)
Lemma join_low n hi lo : 0<=n -> 0<=lo<2^n ->
 Z.lor (Z.shiftl hi n) lo=2^n*hi+lo.
Proof.
 intros Width Low. assert (Disjoint:Z.land (Z.shiftl hi n) lo=0).
 { apply Z.bits_inj;intro i;destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
   rewrite Z.land_spec,Z.bits_0,Z.shiftl_spec by lia;destruct (Z_lt_ge_dec i n).
   - now rewrite Z.testbit_neg_r by lia.
   - rewrite (above_word lo n i Low ltac:(lia));apply Bool.andb_false_r. }
 pose proof (Z.add_lor_land (Z.shiftl hi n) lo) as E;rewrite Disjoint,Z.add_0_r in E.
 rewrite E,Z.shiftl_mul_pow2 by lia;ring.
Qed.

Lemma pack_bits_append a b f : pack_bits (a+b) f=
 2^Z.of_nat a*pack_bits b (fun j=>f (a+j)%nat)+pack_bits a f.
Proof.
 induction b as [|b IH];[rewrite Nat.add_0_r;cbn [pack_bits];ring|].
 rewrite Nat.add_succ_r;cbn [pack_bits];rewrite IH,Nat2Z.inj_add,Z.pow_add_r by lia;ring.
Qed.

Theorem join_packed a b f : Z.lor (Z.shiftl (bits_value b (fun j=>f (a+j)%nat)) (Z.of_nat a))
 (bits_value a f)=bits_value (a+b) f.
Proof.
 rewrite join_low by (lia || exact (proj1(bits_value_spec a f))).
 symmetry;apply pack_bits_append.
Qed.

Definition word64 x := 0 <= x < 2^64.
Lemma mod64_word x : word64 (x mod 2^64).
Proof. apply Z.mod_pos_bound; reflexivity. Qed.
Lemma mod32_word x : word64 (x mod 2^32).
Proof. pose proof (Z.mod_pos_bound x (2^32) ltac:(reflexivity)); unfold word64; lia. Qed.
Lemma w64_word x : word64 (Bits.w64 x).
Proof. apply mod64_word. Qed.
Lemma w64_id x : word64 x -> Bits.w64 x = x.
Proof. apply Z.mod_small. Qed.

Lemma xor_word a b : word64 a -> word64 b -> word64 (Z.lxor a b).
Proof.
 intros A B.
 assert (E : Z.land (Z.lxor a b) (Z.ones 64) = Z.lxor (Z.land a (Z.ones 64)) (Z.land b (Z.ones 64))).
 { apply Z.bits_inj; intro k. rewrite !Z.land_spec,!Z.lxor_spec,!Z.land_spec.
   destruct (Z.testbit a k), (Z.testbit b k), (Z.testbit (Z.ones 64) k); reflexivity. }
 rewrite !Z.land_ones in E by lia. rewrite (Z.mod_small a), (Z.mod_small b) in E by assumption.
 rewrite <-E; apply mod64_word.
Qed.
Lemma and_word a b : word64 b -> word64 (Z.land a b).
Proof.
 intro B. replace b with (Z.land b (Z.ones 64)) by (rewrite Z.land_ones by lia; apply Z.mod_small, B).
 rewrite Z.land_assoc, Z.land_ones by lia. apply mod64_word.
Qed.
Lemma shr_word a n : word64 a -> word64 (Bits.vpsrlq a n).
Proof. intro A;apply shr_range;[exact A|lia]. Qed.
