(* Compose a path with a stronger fetch/read policy on a class of inputs.
   Both conclusions concern the same instruction count and final CPU. *)
From Coq Require Import Bool List.
From Machine.core Require Step Access.
From Machine.core.theory Require Permissions BlockWalk.
Module G := Machine.core.Access.

Definition includes outer inner :=
 (forall x,G.executable inner x=true -> G.executable outer x=true) /\
 (forall x,G.readable inner x=true -> G.readable outer x=true).

Lemma includes_join outer p q : includes outer p -> includes outer q ->
 includes outer (Permissions.join p q).
Proof.
 intros [F R] [F' R'];split;intros x H;apply orb_true_iff in H as [H|H];auto.
Qed.

Lemma includes_union outer phases : Forall (includes outer) phases -> includes outer (Permissions.union phases).
Proof. induction 1;[split;discriminate|apply includes_join;assumption]. Qed.

Lemma union_member phases p : In p phases -> includes (Permissions.union phases) p.
Proof.
 induction phases as [|q ps IH];intros Member;[contradiction|].
 destruct Member as [<-|Member];[split;intros x H;apply orb_true_iff;now left|].
 destruct (IH Member) as [F R];split;intros x H;apply orb_true_iff;right;auto.
Qed.

(* A single run can satisfy several bounds, each selected by a fact about
   the caller's input. Composition preserves the same count and endpoint. *)
Definition execution (request:G.permissions->Prop) writes n s t :=
 Step.run writes n s=Some t /\ (forall p,request p -> G.run p writes n s=Some t).

Lemma checked (request:G.permissions->Prop) inner writes n s t :
 (forall p,request p -> includes p inner) -> G.run inner writes n s=Some t -> execution request writes n s t.
Proof.
 intros Bounds H;split;[exact (Permissions.run_erases _ _ _ _ _ H)|].
 intros p Req;destruct (Bounds p Req) as [Fetch Read];exact (Permissions.run_weaken_permissions _ _ _ _ Fetch Read _ _ H).
Qed.

Lemma append request writes n m s u t :
 execution request writes n s u -> execution request writes m u t -> execution request writes (n+m) s t.
Proof.
 intros [First F] [Last L];split;[eapply Policy.run_append;eassumption|].
 intros p Req;eapply Permissions.run_append;[apply F,Req|apply L,Req].
Qed.
