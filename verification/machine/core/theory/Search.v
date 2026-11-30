(* A bounded search along the deterministic, permission-checked instruction
   stream. A stopped machine rules out a later match at any instruction count. *)
From Machine.core Require State Access.

Inductive outcome :=
| reached (s:State.state)
| stopped
| exhausted.

Section Search.
Variables (access:Access.permissions) (writes:State.policy) (goal:State.state->bool).

Fixpoint until fuel s :=
 if goal s then reached s else
 match fuel with
 | O=>exhausted
 | S n=>match Access.step access writes s with
        | None=>stopped | Some t=>until n t end
 end.

Lemma reached_run fuel : forall s t,until fuel s=reached t ->
 exists n,Access.run access writes n s=Some t /\ goal t=true.
Proof.
 induction fuel as [|k IH];intros s t;cbn [until];destruct (goal s) eqn:Here.
 1,3: intros [= <-];exists O;auto.
 - discriminate.
 - destruct (Access.step access writes s) as [u|] eqn:One;[|discriminate].
   intros End;destruct (IH _ _ End) as (n & Run & Hit).
   exists (S n);split;[cbn [Access.run];now rewrite One|exact Hit].
Qed.

Definition check post fuel s := match until fuel s with
 | reached t=>post t | _=>false end.

Lemma checked_run post fuel s : check post fuel s=true ->
 exists n t,Access.run access writes n s=Some t /\ goal t=true /\ post t=true.
Proof.
 unfold check;destruct (until fuel s) as [t| |] eqn:End;try discriminate.
 intro Post;destruct (reached_run _ _ _ End) as (n & Run & Hit).
 exists n,t;auto.
Qed.

Lemma stopped_misses fuel : forall s,until fuel s=stopped ->
 forall n t,Access.run access writes n s=Some t -> goal t=false.
Proof.
 induction fuel as [|k IH];intros s;cbn [until];destruct (goal s) eqn:Here;try discriminate.
 destruct (Access.step access writes s) as [u|] eqn:One;
   intros Stop [|n] t Run;try (injection Run as <-;exact Here).
 all: cbn [Access.run] in Run;rewrite One in Run;first [discriminate | eapply IH;eassumption].
Qed.
End Search.
