From Coq Require Import List Bool Arith Lia ZArith.
From Machine.core Require Bits State.
From Machine.core.theory Require BitWords.
From Machine.sym Require Import Circuit.
Import ListNotations. Local Open Scope nat_scope.
Local Notation put := Instructions.put.

Fixpoint earlier (n:nat) a := match a with Wire i=>Nat.ltb i n
 | UpperCleared p=>earlier n p | _=>true end.
Definition arguments g := match g with
 | AddQ a b | SubQ a b | MulQ a b | AndQ a b | EqQ a b | OrK a b | MinUQ a b | LessUQ a b=>[a;b]
 | ShiftQ a _ | LeftQ a _=>[a] | MaddQ _ acc a b=>[acc;a;b] end.
Fixpoint ordered n gs := match gs with []=>true | g::t=>
 forallb (earlier n) (arguments g) && ordered (S n) t end.

Lemma evaluate_preserves lane gs n inputs initial w i : i<n ->
 evaluate lane gs n inputs initial w i = w i.
Proof.
 revert n w; induction gs as [|g gs IH]; intros n w H; [reflexivity|].
 cbn [evaluate]; rewrite IH by lia. unfold put.
 destruct (Nat.eqb_spec n i); [lia|reflexivity].
Qed.

Local Lemma operand_ext lane inp ini w w' n a :
 (forall i,i<n -> w i=w' i) -> earlier n a=true ->
 operand lane inp ini w a=operand lane inp ini w' a.
Proof.
 intros E; induction a; cbn [earlier operand]; auto. rewrite Nat.ltb_lt; apply E.
 destruct (lane <? 2); auto.
Qed.

Definition satisfies v n gs := forall i g, nth_error gs i=Some g ->
 v (Wire (n+i)) = denote v g.

Lemma evaluated_gates lane gs n inp ini w : ordered n gs=true ->
 satisfies (operand lane inp ini (evaluate lane gs n inp ini w)) n gs.
Proof.
 revert n w; induction gs as [|g gs IH]; intros n w H i h L.
 - destruct i; discriminate.
 - cbn [ordered] in H; apply Bool.andb_true_iff in H as [Refs Rest].
   cbn [evaluate]. destruct i as [|i].
   + inversion L; subst h. rewrite Nat.add_0_r. cbn [operand].
     rewrite evaluate_preserves by lia. unfold put at 1; rewrite Nat.eqb_refl.
     set (w' := put w n (denote (operand lane inp ini w) g)).
     assert (E : forall a, In a (arguments g) ->
        operand lane inp ini w a=operand lane inp ini (evaluate lane gs (S n) inp ini w') a).
     { intros a A. apply (operand_ext _ _ _ _ _ n).
       - intros j J. rewrite evaluate_preserves by lia. unfold w',put.
         destruct (Nat.eqb_spec n j); [lia|reflexivity].
       - now apply forallb_forall with (x:=a) in Refs. }
     destruct g; cbn [denote]; f_equal; try (apply E; simpl; auto).
     all: try (rewrite !E by (simpl;auto); reflexivity).
   + replace (n+S i) with (S n+i) by lia. apply IH; assumption.
Qed.

Lemma mask_word_bits n f : (forall j,j<n -> f j=0%Z \/ f j=1%Z) ->
 (0 <= mask_word n f < 2^Z.of_nat n)%Z /\
 forall j, j<n -> (Z.testbit (mask_word n f) (Z.of_nat j)=true <-> f j=1%Z).
Proof.
 intro Binary;set (b:=fun j=>Z.eqb (f j) 1).
 assert (Same:mask_word n f=Bits.bits_value n b).
 { apply BitWords.pack_bits_ext;intros j J;unfold b;destruct (Binary j J) as [->| ->];reflexivity. }
 rewrite Same;destruct (BitWords.bits_value_spec n b) as [Range Bit].
 split;[exact Range|intros j J;rewrite Bit by exact J;apply Z.eqb_eq].
Qed.
