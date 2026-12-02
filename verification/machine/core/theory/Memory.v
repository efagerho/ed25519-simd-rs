(* Reading memory back: a load of bytes written from a value returns the
   value, a load is unaffected by stores elsewhere, and a load from a loaded
   image reads the image's bytes. *)
From Coq Require Import ZArith List Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Program.
Import ListNotations.
Local Open Scope Z_scope.

Lemma byte_of_succ v i : 0 <= i -> byte_of v (i + 1) = byte_of (v / 256) i.
Proof.
  intro I. unfold byte_of. f_equal. rewrite Z.div_div by lia.
  f_equal. replace (8 * (i + 1)) with (8 + 8 * i) by ring. rewrite Z.pow_add_r by lia. ring.
Qed.

(* [n] bytes that are the little-endian bytes of [v] load as [v] modulo 2^(8n). *)
Lemma load_bytes n : forall s a v,
  (forall i, (i < n)%nat -> byte s (a + Z.of_nat i) = byte_of v (Z.of_nat i)) ->
  load n s a = v mod 2 ^ (8 * Z.of_nat n).
Proof.
  unfold load; induction n as [|n IH]; intros s a v B; cbn [load read_le].
  - now rewrite Z.mod_1_r.
  - rewrite (IH s (a + 1) (v / 256)).
    + specialize (B 0%nat ltac:(lia)). rewrite Z.add_0_r in B. rewrite B. unfold byte_of.
      rewrite Z.mul_0_r, Z.pow_0_r, Z.div_1_r.
      replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia.
      rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
      rewrite Z.mul_comm, Z.rem_mul_r by lia. ring.
    + intros i I. specialize (B (S i) ltac:(lia)).
      replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) in B by lia.
      rewrite B. replace (Z.of_nat (S i)) with (Z.of_nat i + 1) by lia. apply byte_of_succ. lia.
Qed.

Lemma load8_bytes s a v :
  (forall i, (i < 8)%nat -> byte s (a + Z.of_nat i) = byte_of v (Z.of_nat i)) -> load 8 s a = w64 v.
Proof. intro B. rewrite (load_bytes 8 s a v B). reflexivity. Qed.

(* Two states that agree on [n] bytes load the same value from them. *)
Lemma load_ext n : forall s t a,
  (forall i, (i < n)%nat -> byte s (a + Z.of_nat i) = byte t (a + Z.of_nat i)) ->
  load n s a = load n t a.
Proof.
  intros s t a Equal. apply read_le_ext. intros k K.
  replace k with (Z.of_nat (Z.to_nat k)) by lia. apply Equal; lia.
Qed.

(* A load from a loaded image reads its bytes. *)
Lemma load_loaded n : forall s a k bs, loaded s a bs -> (k + n <= length bs)%nat ->
  load n s (a + Z.of_nat k) = le_value (firstn n (skipn k bs)).
Proof.
  unfold load; induction n as [|n IH]; intros s a k bs L K; cbn [load read_le firstn le_value]; [reflexivity|].
  destruct (skipn k bs) as [|b rest] eqn:Sk.
  - apply (f_equal (@length Z)) in Sk. rewrite length_skipn in Sk. cbn in Sk. lia.
  - cbn [firstn le_value]. rewrite (L k) by lia.
    replace (nth k bs 0) with b
      by (rewrite <- (Nat.add_0_r k), <- nth_skipn, Sk; reflexivity).
    replace (a + Z.of_nat k + 1) with (a + Z.of_nat (S k)) by lia.
    rewrite (IH s a (S k) bs L) by lia.
    replace (skipn (S k) bs) with rest; [reflexivity|].
    rewrite <- (skipn_skipn 1 k), Sk. reflexivity.
Qed.

(* A store changes only the bytes it writes. *)
Lemma byte_store_out pol s a n p t x : store pol s a n p = Some t ->
  (x < a \/ a + Z.of_nat n <= x) -> byte t x = byte s x.
Proof.
  unfold store. destruct (permitted pol a n); [|discriminate]. intros [= <-] X.
  unfold byte, with_mem, write_mem; cbn [mem].
  replace ((a <=? x) && (x <? a + Z.of_nat n))%bool with false; [reflexivity|].
  symmetry. apply Bool.andb_false_iff. destruct X; [left; apply Z.leb_gt|right; apply Z.ltb_ge]; lia.
Qed.

Lemma byte_store_in pol s a n p t i : store pol s a n p = Some t -> 0 <= i < Z.of_nat n ->
  byte t (a + i) = p i mod 256.
Proof.
  unfold store. destruct (permitted pol a n); [|discriminate]. intros [= <-] I.
  unfold byte, with_mem, write_mem; cbn [mem].
  replace ((a <=? a + i) && (a + i <? a + Z.of_nat n))%bool with true
    by (symmetry; apply Bool.andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  f_equal. f_equal. ring.
Qed.

(* A qword store reads back as the stored word. *)
Lemma load_store8 pol s a v t : store pol s a 8 (byte_of v) = Some t -> load 8 t a = w64 v.
Proof.
  intro S. apply load8_bytes. intros i I.
  rewrite (byte_store_in _ _ _ _ _ _ _ S) by lia.
  unfold byte_of. apply Z.mod_mod. lia.
Qed.

Lemma byte_of_w64 x i : 0 <= i < 8 -> byte_of (w64 x) i = byte_of x i.
Proof.
  intro I. unfold byte_of, w64. change 256 with (2 ^ 8).
  rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
  apply Z.bits_inj'. intros n N. rewrite !Z.land_spec, !Z.shiftr_spec by lia.
  destruct (Z.ltb_spec n 8) as [L|L].
  - rewrite Z.land_spec, (Z.ones_spec_low 64) by lia. now rewrite Bool.andb_true_r.
  - rewrite !(Z.ones_spec_high 8) by lia. now rewrite !Bool.andb_false_r.
Qed.

(* Lane [j] of a stored vector reads back from its eight bytes. *)
Lemma load_store_lanes pol s a (v : nat -> Z) t j : store pol s a 64 (vbytes v) = Some t ->
  (j < 8)%nat -> load 8 t (a + 8 * Z.of_nat j) = w64 (v j).
Proof.
  intros S J. apply load8_bytes. intros i I.
  replace (a + 8 * Z.of_nat j + Z.of_nat i) with (a + (8 * Z.of_nat j + Z.of_nat i)) by ring.
  rewrite (byte_store_in _ _ _ _ _ _ _ S) by lia.
  unfold vbytes.
  assert (Q : (8 * Z.of_nat j + Z.of_nat i) / 8 = Z.of_nat j)
    by (rewrite Z.mul_comm, Z.div_add_l by lia; rewrite Z.div_small by lia; lia).
  assert (R : (8 * Z.of_nat j + Z.of_nat i) mod 8 = Z.of_nat i)
    by (rewrite Z.mul_comm, Z.add_comm, Z.mod_add by lia; apply Z.mod_small; lia).
  rewrite Q, R, Nat2Z.id. unfold byte_of. apply Z.mod_mod. lia.
Qed.

Lemma load_range n : forall s a, 0 <= load n s a < 2 ^ (8 * Z.of_nat n).
Proof.
  unfold load; induction n as [|n IH]; intros s a; cbn [load read_le]; [cbn; lia|].
  pose proof (IH s (a + 1)). assert (0 <= byte s a < 256) by (unfold byte; apply Z.mod_pos_bound; lia).
  replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.

Lemma load8_range s a : 0 <= load 8 s a < 2 ^ 64.
Proof. exact (load_range 8 s a). Qed.
