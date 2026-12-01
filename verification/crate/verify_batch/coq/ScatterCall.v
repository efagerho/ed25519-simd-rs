(* A continuous execution from a scorer state to the physical scatter entry,
   with the per-row verdicts used when the caller publishes its output. *)
From Coq Require Import ZArith.
From Machine.core Require State Step.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require ScoredChunk.
From Machine Require sym.cursors.CursorProgram.
Definition by_run {window:BatchWindow.t} (run:nat->State.state->option State.state) pol bias pc e s:=
 exists n t p bank prior mask,run n s=Some t /\
 CursorProgram.at_cursor e (Return.writable e) p bank t /\ @ScoreTail.entry window bias pc e prior p mask /\
 forall m,ScorePublish.stored e p mask m -> @ScoredChunk.outputs window pol e m.

Definition reached {window:BatchWindow.t} pol bias pc e:=
 @by_run window (Step.run (Return.store_policy e)) pol bias pc e.

Lemma prefix {window:BatchWindow.t} run pol bias pc e n s u :
 (forall n m s u t,run n s=Some u -> run m u=Some t -> run (n+m)%nat s=Some t) ->
 run n s=Some u -> by_run run pol bias pc e u -> by_run run pol bias pc e s.
Proof.
 intros Append First (m & t & p & ks & prior & mask & Last & End).
 exists (n+m)%nat,t,p,ks,prior,mask;split;[eapply Append;eassumption|exact End].
Qed.

(* Consecutive callees may have different read and execute permissions.
   Compose their checked runs while carrying the same scatter result. *)
From Machine.core.theory Require Permissions.
Lemma checked_prefix {window:BatchWindow.t} first last writes pol bias pc e n s u :
 Machine.core.Access.run first writes n s=Some u ->
 by_run (Machine.core.Access.run last writes) pol bias pc e u ->
 by_run (Machine.core.Access.run (Permissions.join first last) writes) pol bias pc e s.
Proof.
 intros First (m & t & p & ks & prior & mask & Last & End).
 exists (n+m)%nat,t,p,ks,prior,mask;split;[eapply Permissions.run_join;eassumption|exact End].
Qed.

Lemma weaken {window:BatchWindow.t} inner outer writes pol bias pc e s :
 (forall x,Machine.core.Access.executable inner x=true -> Machine.core.Access.executable outer x=true) ->
 (forall x,Machine.core.Access.readable inner x=true -> Machine.core.Access.readable outer x=true) ->
 by_run (Machine.core.Access.run inner writes) pol bias pc e s ->
 by_run (Machine.core.Access.run outer writes) pol bias pc e s.
Proof.
 intros Fetch Read (n & t & p & ks & prior & mask & Run & End).
 exists n,t,p,ks,prior,mask;split;[eapply Permissions.run_weaken_permissions;eassumption|exact End].
Qed.
