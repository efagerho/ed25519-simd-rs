(* Finite traces for deterministic witness generators. The caller chooses
   the transition, state and events; this module has no instruction semantics. *)
From Coq Require Import List Lia.
Import ListNotations.
Section Traces.
Context {CPU Event : Type}.
Definition tick := CPU -> option (CPU * list Event).
Inductive steps (next:tick) : CPU -> list Event -> CPU -> Prop :=
| stop s : steps next s [] s
| advance s mid last own tail : next s=Some(mid,own) ->
    steps next mid tail last -> steps next s (own++tail) last.

Lemma append next s xs mid : steps next s xs mid ->
 forall ys last, steps next mid ys last -> steps next s (xs++ys) last.
Proof. induction 1;intros ys final R;[exact R|rewrite <-app_assoc;eapply advance;eauto]. Qed.

Fixpoint run (n:nat) (next:tick) s := match n with
 | O=>Some(s,[]) | S k=>match next s with
 | None=>None | Some(mid,ws)=>option_map (fun '(t,tail)=>(t,ws++tail)) (run k next mid) end end.
Lemma run_split next k : forall n s t ws,run (k+n) next s=Some(t,ws) ->
 exists u pre tail,run k next s=Some(u,pre) /\ run n next u=Some(t,tail) /\ ws=pre++tail.
Proof.
 induction k as [|k IH];intros n s t ws Full.
 - exists s,[],ws;auto.
 - cbn [Nat.add run] in Full;destruct (next s) as [[u own]|] eqn:Tick;[|discriminate].
   destruct (run (k+n) next u) as [[v writes]|] eqn:More;[|discriminate];injection Full as <- <-.
   destruct (IH n _ _ _ More) as (mid & pre & tail & Left & Right & ->).
   exists mid,(own++pre),tail;split;[cbn [run];now rewrite Tick,Left|split;[exact Right|apply app_assoc]].
Qed.

Lemma run_prefix n next : forall s t ws,run n next s=Some(t,ws) -> forall k,(k<=n)%nat ->
 exists mid pre tail,run k next s=Some(mid,pre) /\ ws=pre++tail.
Proof.
 intros s t ws Full k K;replace n with (k+(n-k))%nat in Full by lia.
 destruct (run_split next k _ _ _ _ Full) as (mid & pre & tail & Left & _ & Log);eauto.
Qed.

Lemma run_append next n : forall s mid xs,run n next s=Some(mid,xs) ->
 forall k t ys,run k next mid=Some(t,ys) -> run (n+k) next s=Some(t,xs++ys).
Proof.
 induction n as [|n IH];intros s mid xs F k t ys G;cbn [run] in F.
 - injection F as <- <-;exact G.
 - destruct(next s) as [[u own]|] eqn:E;try discriminate.
   destruct(run n next u) as [[v rest]|] eqn:R;try discriminate;injection F as <- <-.
   cbn [Nat.add run];rewrite E,(IH _ _ _ R _ _ _ G);cbn [option_map];now rewrite app_assoc.
Qed.

Lemma run_steps n next : forall s t ws, run n next s=Some(t,ws) -> steps next s ws t.
Proof.
 induction n as [|n IH];intros s t ws R;cbn [run] in R.
 - injection R as <- <-;constructor.
 - destruct (next s) as [[mid own]|] eqn:F;try discriminate.
   destruct (run n next mid) as [[last tail]|] eqn:T;try discriminate;injection R as <- <-.
   eapply advance;[exact F|eapply IH;exact T].
Qed.

Fixpoint observe fuel (next:tick) st : CPU * list Event := match fuel with
| O=>(st,[]) | S n=>match next st with
 | Some (mid,ws)=>let '(t,tail):=observe n next mid in (t,ws++tail)
 | None=>(st,[]) end end.
Lemma observe_steps fuel (next:tick) : forall st,
 let '(t,ws):=observe fuel next st in steps next st ws t.
Proof.
 induction fuel as [|n IH];intros st;cbn [observe];[constructor|].
 destruct (next st) as [[mid ws]|] eqn:F;[|constructor].
 specialize (IH mid);destruct (observe n next mid) as [t tail];eapply advance;eauto.
Qed.

End Traces.
