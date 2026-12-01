(* Iterating a partial step function.

   [Step.run pol] and [Access.run p pol] are both this iteration, of
   [Step.step pol] and of [Access.step p pol]. The composition laws are
   proved here once and serve both machines. *)
From Coq Require Import Arith.

Section Iterate.
Context {A : Type}.
Variable step : A -> option A.

Fixpoint iterate (n : nat) (s : A) : option A :=
  match n with
  | O => Some s
  | S k => match step s with Some t => iterate k t | None => None end
  end.

Lemma iterate_add n : forall m s,
  iterate (n + m) s = match iterate n s with Some u => iterate m u | None => None end.
Proof.
  induction n as [|n IH]; intros m s; [reflexivity|]. cbn [Nat.add iterate].
  destruct (step s); [apply IH|reflexivity].
Qed.

Lemma iterate_append n m s u t :
  iterate n s = Some u -> iterate m u = Some t -> iterate (n + m) s = Some t.
Proof. intros Prefix Tail. now rewrite iterate_add, Prefix. Qed.

Lemma iterate_prefix k n s t : iterate (k + n) s = Some t ->
  exists u, iterate k s = Some u /\ iterate n u = Some t.
Proof.
  rewrite iterate_add. destruct (iterate k s) as [u|]; [|discriminate].
  intro Tail. exists u. split; [reflexivity|exact Tail].
Qed.
End Iterate.

(* A run of one step function is a run of any step function that takes at
   least the same steps. *)
Lemma iterate_weaken {A : Type} (inner outer : A -> option A) :
  (forall s t, inner s = Some t -> outer s = Some t) ->
  forall n s t, iterate inner n s = Some t -> iterate outer n s = Some t.
Proof.
  intros Sub n. induction n as [|n IH]; intros s t; cbn [iterate]; [exact (fun H => H)|].
  destruct (inner s) as [u|] eqn:One; [|discriminate].
  rewrite (Sub _ _ One). apply IH.
Qed.

(* A relation that single steps preserve is preserved by runs. *)
Lemma iterate_simulation {A B : Type} (related : A -> B -> Prop)
      (left : A -> option A) (right : B -> option B) :
  (forall a b a', related a b -> left a = Some a' ->
     exists b', right b = Some b' /\ related a' b') ->
  forall n a b a', related a b -> iterate left n a = Some a' ->
    exists b', iterate right n b = Some b' /\ related a' b'.
Proof.
  intros Sim n. induction n as [|n IH]; intros a b a' R; cbn [iterate].
  - intro H. injection H as <-. exists b. split; [reflexivity|exact R].
  - destruct (left a) as [x|] eqn:One; [|discriminate]. intro Rest.
    destruct (Sim _ _ _ R One) as [y [Two Ry]]. rewrite Two. exact (IH _ _ _ Ry Rest).
Qed.
