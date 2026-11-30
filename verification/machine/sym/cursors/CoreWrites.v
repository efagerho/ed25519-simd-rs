(* Hand the physical return state and its recorded stores to a symbolic caller. *)
From Coq Require Import List Bool ZArith.
From Machine.core Require Import State Step.
From Machine.core.theory Require Import StoreEvents.
From Machine Require sym.cursors.LinkedCalls sym.cursors.LinkedRun.
From Machine Require sym.cursors.Related sym.cursors.StateView sym.cursors.CursorProgram.

Definition resume prior t ws:=LinkedRun.Cursor (rip t) (StateView.cpu t) (cf t) (LinkedRun.log prior++ws).

Theorem handoff e allowed pol prior bank n s t :
 (forall x,writable pol x=true -> allowed x) ->
 CursorProgram.at_cursor e allowed prior bank s -> run pol n s=Some t ->
 exists ws,trace s n t ws /\ CursorProgram.at_cursor e allowed (resume prior t ws) (kmasks t) t.
Proof.
 intros Lend [_ [WF [[Paid Memory] R]]] Run.
 destruct (of_run _ _ _ _ Run) as [ws Path].
 pose proof (policies _ _ _ _ Path pol) as G;cbv beta in G;rewrite Run in G.
 destruct (permits pol ws) eqn:Safe;[|discriminate].
 apply permitted_events in Safe.
 exists ws;split;[exact Path|].
 split;[symmetry;apply Basics.w64_idem|split;[apply StateView.words|split;[|apply StateView.represents]]].
 split;cbn [resume LinkedRun.machine LinkedRun.log].
 - apply Forall_app;split;[exact Paid|eapply Forall_impl;[|exact Safe];intros w Allow x X;apply Lend,Allow,X].
 - intros x;change (byte t x=W.replay (LinkedCalls.mem e) (LinkedRun.log prior++ws) x).
   rewrite W.replay_app,(replay _ _ _ _ Path).
   apply W.replay_ext;intro a;rewrite (Related.rd_mem _ _ _ _ WF R);apply Memory.
Qed.
