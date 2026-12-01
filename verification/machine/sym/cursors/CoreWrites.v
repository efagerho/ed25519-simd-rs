(* Hand the physical return state and its recorded stores to a symbolic caller. *)
From Coq Require Import List Bool ZArith.
From Machine.core Require Import State Step.
From Machine.core.theory Require Import StoreEvents.
From Machine.core.theory Require Permissions.
From Machine Require sym.cursors.Correspond.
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

(* Use a block proved on the core from a cursor. The cursor supplies the
   entry state; the state the block reaches becomes the next cursor, with
   its registers and bytes read through [StateView.cpu]. *)
Theorem adapt e allowed perm pol prior bank n (pre:state->Prop) (post:state->state->Prop) :
 (forall x,writable pol x=true -> allowed x) ->
 (forall c,pre c -> exists t,Machine.core.Access.run perm pol n c=Some t /\ post c t) ->
 forall c,CursorProgram.at_cursor e allowed prior bank c -> pre c ->
 exists t ws,Machine.core.Access.run perm pol n c=Some t /\ post c t /\
   CursorProgram.at_cursor e allowed (resume prior t ws) (kmasks t) t.
Proof.
 intros Lend Block c Cur Pre;destruct (Block c Pre) as (t & Run & Post).
 destruct (handoff _ _ _ _ _ _ _ _ Lend Cur (Permissions.run_erases _ _ _ _ _ Run)) as (ws & _ & Next).
 exists t,ws;auto.
Qed.

(* What the entry state of such a block is, in the cursor's terms. *)
Section Entry.
Variables (e:LinkedCalls.cpu) (allowed:Z->Prop) (p:LinkedRun.cursor) (bank:nat->nat->bool) (c:state).
Hypothesis at_entry : CursorProgram.at_cursor e allowed p bank c.
Lemma entry_reg g : reg c g=LinkedCalls.regs (LinkedRun.machine p) (Correspond.gn g).
Proof. destruct at_entry as [_ [W [_ R]]];exact (Related.rd_reg _ _ _ _ W R g). Qed.
Lemma entry_byte a : byte c a=LinkedCalls.mem (LinkedRun.machine p) a.
Proof. destruct at_entry as [_ [W [_ R]]];exact (Related.rd_mem _ _ _ _ W R a). Qed.
Lemma entry_loaded o text : LinkedRun.available e allowed o text -> bytes_at (byte c) o text.
Proof.
 intros [Map Apart];destruct at_entry as [_ [W [Paid R]]].
 exact (Related.rd_image W R (LinkedRun.image_after _ _ _ _ _ Paid Map Apart)).
Qed.
End Entry.
