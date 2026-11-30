(* The optional memory policy.

   A run under a policy is a run of the unchecked machine, and it leaves
   every byte outside the policy's writable set as it found it. A proof can
   therefore establish confinement of all stores, at every prefix of an
   execution, simply by exhibiting a successful run under the policy. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics.
Import ListNotations.
Local Open Scope Z_scope.

Lemma permitted_in pol a n x : permitted pol a n = true ->
  a <= x < a + Z.of_nat n -> writable pol x = true.
Proof.
  unfold permitted. rewrite forallb_forall. intros P X.
  replace x with (a + Z.of_nat (Z.to_nat (x - a))) by lia. apply P, in_seq. lia.
Qed.

Lemma store_outside pol s a n p t x : store pol s a n p = Some t ->
  writable pol x = false -> mem t x = mem s x.
Proof.
  unfold store. destruct (permitted pol a n) eqn:P; [|discriminate].
  intro H; injection H as <-. intro X. cbn [mem with_mem]. unfold write_mem.
  destruct ((a <=? x) && (x <? a + Z.of_nat n)) eqn:In; [|reflexivity].
  apply andb_true_iff in In as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
  rewrite (permitted_in _ _ _ x P) in X by lia. discriminate.
Qed.

Definition includes (outer inner : policy) :=
  forall a, writable inner a = true -> writable outer a = true.

Lemma store_weaken inner outer : includes outer inner -> forall s a n f t,
  store inner s a n f = Some t -> store outer s a n f = Some t.
Proof.
  intros Sub s a n f t. unfold store. destruct (permitted inner a n) eqn:P; [|discriminate].
  assert (permitted outer a n = true) as ->.
  { unfold permitted. apply forallb_forall. intros i I. apply Sub.
    apply (permitted_in _ _ _ _ P). apply in_seq in I. lia. }
  auto.
Qed.

(* Take a successful instruction apart until its final state is explicit. *)
Ltac crack H :=
  repeat first
    [ discriminate H
    | match type of H with
      | context [store ?p ?s ?a ?n ?f] =>
          let E := fresh "St" in destruct (store p s a n f) eqn:E; cbn [option_map] in H
      | context [option_map _ ?o] => destruct o eqn:?; cbn [option_map] in H
      | context [match ?x with _ => _ end] => destruct x eqn:?
      end ].

Section Weaken.
Variables (pol outer : policy).
Hypothesis Sub : includes outer pol.

Lemma store_lanes_weaken base on v : forall n j s t,
  store_lanes pol s base on v j n = Some t -> store_lanes outer s base on v j n = Some t.
Proof.
  induction n as [|n IH]; intros j s t; cbn [store_lanes]; [exact (fun H => H)|].
  destruct (on j).
  - destruct (store pol s _ 8 _) as [u|] eqn:E; [|discriminate].
    rewrite (store_weaken _ _ Sub _ _ _ _ _ E). apply IH.
  - apply IH.
Qed.
Theorem exec_weaken i next s t : exec pol i next s = Some t -> exec outer i next s = Some t.
Proof.
  destruct i; unfold exec; intro H; try exact H;
  repeat match goal with
  | |- context [if ?c then _ else _] => destruct c
  | |- context [match ?x with (_, _) => _ end] => destruct x
  end; try exact H; try discriminate;
  match type of H with
  | context [store_lanes pol ?s ?b ?on ?v ?j ?n] =>
      destruct (store_lanes pol s b on v j n) as [u|] eqn:E;
      [rewrite (store_lanes_weaken _ _ _ _ _ _ _ E); exact H|cbn [option_map] in H; discriminate]
  | context [store pol ?s ?a ?n ?p] =>
      destruct (store pol s a n p) as [u|] eqn:E;
      [rewrite (store_weaken _ _ Sub _ _ _ _ _ E); exact H|cbn [option_map] in H; discriminate]
  end.
Qed.

Theorem step_weaken s t : step pol s = Some t -> step outer s = Some t.
Proof. unfold step. destruct (decode (window s)) as [[len i]|]; [apply exec_weaken|discriminate]. Qed.

Theorem run_weaken n : forall s t, run pol n s = Some t -> run outer n s = Some t.
Proof.
  induction n as [|n IH]; intros s t; cbn [run]; [exact (fun H => H)|].
  destruct (step pol s) as [u|] eqn:S; [|discriminate].
  rewrite (step_weaken _ _ S). apply IH.
Qed.

End Weaken.

Corollary run_erase pol n s t : run pol n s = Some t -> run open n s = Some t.
Proof. apply run_weaken. now intros x _. Qed.

Lemma store_lanes_outside pol base on v x : writable pol x = false -> forall n j s t,
  store_lanes pol s base on v j n = Some t -> mem t x = mem s x.
Proof.
  intro X. induction n as [|n IH]; intros j s t; cbn [store_lanes].
  - intro H; injection H as <-. reflexivity.
  - destruct (on j).
    + destruct (store pol s _ 8 _) as [u|] eqn:E; [|discriminate]. intro H.
      rewrite (IH _ _ _ H). exact (store_outside _ _ _ _ _ _ _ E X).
    + apply IH.
Qed.

Lemma some_inj {A} (a b : A) : Some a = Some b -> a = b.
Proof. intro H; now injection H. Qed.

(* A successful instruction changes only bytes the policy lets it write. *)
Theorem exec_confined pol i next s t : exec pol i next s = Some t ->
  forall x, writable pol x = false -> mem t x = mem s x.
Proof.
  intros H x X. destruct i; unfold exec in H; crack H;
  match goal with E : Some _ = Some ?t |- _ => apply some_inj in E; subst t end;
  try reflexivity;
  first
    [ match goal with St : store pol _ _ _ _ = Some _ |- _ => exact (store_outside _ _ _ _ _ _ _ St X) end
    | match goal with St : store_lanes pol _ _ _ _ _ _ = Some _ |- _ =>
        exact (store_lanes_outside _ _ _ _ _ X _ _ _ _ St) end ].
Qed.

Theorem step_confined pol s t : step pol s = Some t ->
  forall x, writable pol x = false -> mem t x = mem s x.
Proof.
  unfold step. destruct (decode (window s)) as [[len i]|]; [apply exec_confined|discriminate].
Qed.

Theorem run_confined pol n : forall s t, run pol n s = Some t ->
  forall x, writable pol x = false -> mem t x = mem s x.
Proof.
  induction n as [|n IH]; intros s t; cbn [run].
  - intro H; injection H as <-. reflexivity.
  - destruct (step pol s) as [u|] eqn:S; [|discriminate]. intros H x X.
    rewrite (IH _ _ H x X). exact (step_confined _ _ _ S x X).
Qed.

(* Every byte of a multi-byte operand survives a run that forbids
   stores throughout that operand. *)
Lemma load_after pol n s t : run pol n s=Some t -> forall width a,
  (forall x,a<=x<a+Z.of_nat width -> writable pol x=false) ->
  load width t a=load width s a.
Proof.
  intros Run width a Outside. apply read_le_ext. intros k K. unfold byte.
  now rewrite (run_confined _ _ _ _ Run (a+k) (Outside (a+k) ltac:(lia))).
Qed.

(* Every prefix of a successful run is itself a successful run, so the
   guarantee above holds at every intermediate state. *)
Lemma run_prefix pol n : forall k s t, run pol (k + n) s = Some t ->
  exists u, run pol k s = Some u /\ run pol n u = Some t.
Proof.
  intros k; induction k as [|k IH]; intros s t; cbn [Nat.add run].
  - intro H. exists s. split; [reflexivity|exact H].
  - destruct (step pol s) as [u|]; [apply IH|discriminate].
Qed.

(* Every ordinary prefix before a given instruction pointer runs with the
   same store permissions as a checked execution that reaches that pointer.
   This includes stores that leave the old bytes intact. *)
Definition before (target:Z) n s := forall k t, (k<n)%nat ->
  run open k s=Some t -> rip t<>target.

Definition safe_before pol target s := forall n t,
  before target n s -> run open n s=Some t -> run pol n s=Some t.

Theorem reaches_safe_before pol n s t :
  run pol n s=Some t -> safe_before pol (rip t) s.
Proof.
  intros Run k u Before Open.
  assert (K:(k<=n)%nat).
  { destruct (Nat.le_gt_cases k n) as [K|K];[exact K|].
    exfalso;apply (Before n t K (run_erase _ _ _ _ Run));reflexivity. }
  replace n with (k+(n-k))%nat in Run by lia.
  destruct (run_prefix _ _ _ _ _ Run) as [v [Checked _]].
  pose proof (run_erase _ _ _ _ Checked) as Same.
  rewrite Open in Same;injection Same as ->;exact Checked.
Qed.
