(* Byte-addressed regions and little-endian words, independently of any
   program layout or symbolic memory representation. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Import BitWords.
From Machine.core.theory Require Memory.
Local Open Scope Z_scope.
Definition bytes := Z -> Z.
Notation word_byte := Bits.byte_of (only parsing).
Notation write_bytes := State.write_mem (only parsing).
Definition disjoint x n y m := x+n <= y \/ y+m <= x.

Lemma disjoint_of_exclusion a n b m : 0<n -> 0<m -> (forall x,b<=x<b+m -> ~(a<=x<a+n)) -> disjoint a n b m.
Proof.
 intros N M Ex;unfold disjoint. destruct (Z_le_dec (a+n) b);[auto|right].
 destruct (Z_le_dec (b+m) a);[auto|]. exfalso;apply (Ex (Z.max a b));lia.
Qed.

Definition byte_memory (flat : bytes) := forall x, 0 <= flat x < 256.
Notation read_le := State.read_le (only parsing).
Definition read_word := read_le 8.

Lemma word_byte_zero w : word_byte w 0 = w mod 256.
Proof. unfold word_byte; now rewrite Z.div_1_r. Qed.
Lemma word_byte_next w k : 0 <= k -> word_byte w (k+1) = word_byte (w/256) k.
Proof. apply Memory.byte_of_succ. Qed.
Lemma word_byte_bound w k : 0 <= word_byte w k < 256.
Proof. unfold word_byte; apply Z.mod_pos_bound; lia. Qed.

Lemma read_le_bound n flat a : byte_memory flat -> 0 <= read_le n flat a < 256^Z.of_nat n.
Proof.
 intro B; revert a; induction n; intro a; [cbn; lia|].
 cbn [read_le]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 specialize (IHn (a+1)); specialize (B a). lia.
Qed.
Lemma read_word_bound flat a : byte_memory flat -> word64 (read_word flat a).
Proof. intro B; exact (read_le_bound 8 flat a B). Qed.

(* Reconstruction is modulo 2^64 without a bound, and exact for word64.
   Neither direction assumes that a byte array already has a logical view. *)
Lemma read_le_encoded n w flat a :
 (forall k, 0 <= k < Z.of_nat n -> flat (a+k) = word_byte w k) ->
 read_le n flat a = w mod 256^Z.of_nat n.
Proof.
 revert w a; induction n as [|n IH]; intros w a E.
 - cbn [read_le Z.of_nat]; now rewrite Z.mod_1_r.
 - cbn [read_le]. rewrite (IH (w/256)).
   + replace (flat a) with (word_byte w 0) by (rewrite <-E by lia; now rewrite Z.add_0_r).
     rewrite word_byte_zero,Nat2Z.inj_succ,Z.pow_succ_r by lia.
     symmetry; apply Z.rem_mul_r; [lia|apply Z.pow_pos_nonneg; lia].
   + intros k K. replace (a+1+k) with (a+(k+1)) by ring.
     rewrite E by lia. apply word_byte_next; lia.
Qed.
Lemma read_word_encoded w flat a :
 (forall k, 0 <= k < 8 -> flat (a+k) = word_byte w k) ->
 read_word flat a = w mod 2^64.
Proof. exact (read_le_encoded 8 w flat a). Qed.
Lemma read_word_exact w flat a : word64 w ->
 (forall k, 0 <= k < 8 -> flat (a+k) = word_byte w k) -> read_word flat a = w.
Proof. intros W E; rewrite (read_word_encoded _ _ _ E); now apply Z.mod_small. Qed.

Lemma read_le_byte n flat a j : byte_memory flat -> (j < n)%nat ->
 word_byte (read_le n flat a) (Z.of_nat j) = flat (a+Z.of_nat j).
Proof.
 intro B; revert a j; induction n as [|n IH]; intros a [|j] J; try lia; cbn [read_le].
 - rewrite word_byte_zero. replace (256 * read_le n flat (a+1)) with
     (read_le n flat (a+1) * 256) by ring.
   rewrite Z.mod_add by lia. rewrite Z.mod_small by apply B. now rewrite Z.add_0_r.
 - rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat j)) with (Z.of_nat j+1) by lia.
   rewrite word_byte_next by lia.
   replace (256 * read_le n flat (a+1)) with (read_le n flat (a+1) * 256) by ring.
   rewrite Z.div_add by lia. rewrite Z.div_small by apply B. cbn [Z.add].
   rewrite IH by lia. f_equal; lia.
Qed.
Lemma read_word_byte flat a k : byte_memory flat -> 0 <= k < 8 ->
 word_byte (read_word flat a) k = flat (a+k).
Proof.
 intros B K. replace k with (Z.of_nat (Z.to_nat k)) by (rewrite Z2Nat.id; lia).
 apply read_le_byte; auto; lia.
Qed.

Lemma write_at flat start n val k : 0<=k<n ->
 write_bytes flat start n val (start+k) = val k.
Proof. intro K; unfold write_bytes.
 rewrite (proj2 (Z.leb_le start (start+k)) ltac:(lia)), (proj2 (Z.ltb_lt (start+k) (start+n)) ltac:(lia)).
 now replace (start+k-start) with k by lia. Qed.
Lemma write_outside flat start n val x : ~ (start<=x<start+n) ->
 write_bytes flat start n val x = flat x.
Proof. intro H; unfold write_bytes. destruct (_ && _)%bool eqn:B; [|reflexivity].
 apply Bool.andb_true_iff in B as [A B]; apply Z.leb_le in A; apply Z.ltb_lt in B; lia. Qed.

Lemma write_bytes_well_formed flat a n payload :
 byte_memory flat -> (forall k, 0 <= k < n -> 0 <= payload k < 256) ->
 byte_memory (write_bytes flat a n payload).
Proof.
 intros B P x; unfold write_bytes. destruct (_ && _)%bool eqn:E; [|apply B].
 apply Bool.andb_true_iff in E as [L U]. apply Z.leb_le in L; apply Z.ltb_lt in U.
 apply P; lia.
Qed.
Theorem write_read_word flat a w : word64 w ->
 read_word (write_bytes flat a 8 (word_byte w)) a = w.
Proof. intro W; apply read_word_exact; auto using write_at. Qed.
Definition buffer_words flat base k := read_word flat(base+8*Z.of_nat k).

Notation vector_byte := Step.vbytes (only parsing).
