From ProofArithmetic Require Import Radix.
(* One lane of the comparison and bias block, over arbitrary incoming vector
   and mask registers. Only the four transposed words and three RIP loads
   survive. *)
From Coq Require Import List ZArith Lia.
From Machine.core.theory Require Import SymbolicMasks.
From Curve25519 Require Import Scalar SignedRadix16.
From Ed25519Simd.SignatureScalar Require Import Program Arithmetic.
Import ListNotations. Local Open Scope Z_scope.

Section Circuit.
Variables (r:nat->Z) (ks:nat->bool) (acc:Z) (rd:Z->Z) (t:Z).
Let ops:=compare_order t++bias_words.
Let start:=Lane r ks acc.
Let compared:=fold_left (item_step_for_bit true true rd) (compare_order t) start.
Let st:=fold_left (item_step_for_bit true true rd) ops start.
Let ok:=below (r 8%nat) (r 9%nat) (r 10%nat) (r 11%nat) (rd t) (rd (t+8)) (rd (t+24)).
Local Lemma flag_value : mask compared 1%nat=ok.
Proof.
 unfold ok,below.
 replace 0 with (Z.lxor (r 4%nat) (r 4%nat)) at 1 by apply Z.lxor_nilpotent.
 reflexivity.
Qed.
Lemma circuit_words : mask st 1%nat=ok /\ forall i,(i<4)%nat ->
 zmm st i=if ok then output_word (r 8%nat) (r 9%nat) (r 10%nat) (r 11%nat) i else B.
Proof.
 split;[exact flag_value|].
 intros i I. unfold st,ops;rewrite fold_left_app;fold compared.
 assert (Pack:forall (v:lane_state) n,(n<4)%nat ->
   zmm (fold_left (item_step_for_bit true true rd) bias_words v) n=
   if mask v 1%nat then output_word (zmm v 8%nat) (zmm v 9%nat) (zmm v 10%nat) (zmm v 11%nat) n else B)
   by (intros v [|[|[|[|n]]]] N;try lia;reflexivity).
 rewrite Pack,flag_value by assumption;reflexivity.
Qed.
Lemma high_mask_clear word_bit : mask (fold_left (item_step_for_bit false word_bit rd) ops start) 1%nat=false.
Proof. destruct word_bit;reflexivity. Qed.
End Circuit.

(* The lane result from the four words of a scalar and the three linked
   order words: the acceptance bit and the biased (or bias-only) words. *)
Lemma lane_result (r:nat->Z) ks acc rd t j : (j<8)%nat ->
 (forall i,(i<4)%nat -> 0<=r (8+i)%nat<Q) -> rd t=l0 -> rd (t+8)=l1 -> rd (t+24)=l3 ->
 let x:=four_words (r 8%nat) (r 9%nat) (r 10%nat) (r 11%nat) in
 let st:=fold_left (item_step_for_bit (j<?8)%nat (j<?16)%nat rd) (compare_order t++bias_words) (Lane r ks acc) in
 mask st 1%nat=(x<?L) /\ forall i,(i<4)%nat -> zmm st i=qword_chunk ((if x<?L then x else 0)+bias 64) i.
Proof.
 intros J Bound L0 L1 L3 x st.
 assert (Low:(j<?8)%nat=true) by (apply Nat.ltb_lt;exact J).
 assert (Word:(j<?16)%nat=true) by (apply Nat.ltb_lt;lia).
 unfold st;rewrite Low,Word.
 destruct (circuit_words r ks acc rd t) as [M V].
 pose proof (Bound 0%nat ltac:(lia)) as A;pose proof (Bound 1%nat ltac:(lia)) as Bb.
 pose proof (Bound 2%nat ltac:(lia)) as C;pose proof (Bound 3%nat ltac:(lia)) as D.
 cbn [Nat.add] in A,Bb,C,D.
 rewrite L0,L1,L3 in M,V.
 rewrite below_correct in M,V by assumption. fold x in M,V.
 split;[exact M|].
 intros i I;rewrite V by exact I;destruct (x<?L).
 - apply biased_chunk;assumption.
 - now apply rejected_chunk.
Qed.

Lemma high_result (r:nat->Z) ks acc rd t j : (8<=j)%nat ->
 mask (fold_left (item_step_for_bit (j<?8)%nat (j<?16)%nat rd) (compare_order t++bias_words) (Lane r ks acc)) 1%nat=false.
Proof. intro H;rewrite (proj2 (Nat.ltb_ge _ _) H);apply high_mask_clear. Qed.
