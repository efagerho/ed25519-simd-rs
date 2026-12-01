(* One window ends at the physical RET or the staging loop's back edge.
   The frame includes output bytes belonging to all earlier descriptors. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun.
From Machine.core Require State Step.
From Machine.core.theory Require Permissions BlockWalk.
From Ed25519Simd.VerifyBatch Require Import Policy Audit.
From Ed25519Simd.VerifyBatch Require ScoredChunk.
Local Open Scope Z_scope.

Section Window.
Context {window:BatchWindow.t}.
Definition finished pol bias pc e t:=exists edge ks,cursor_at e (RejectExecution.at_end edge) ks t /\
 RejectExecution.post_with (ScoredChunk.outputs pol e) (bias+pc) e edge.

Definition result pol bias pc e s:=exists n t,
 Step.run (Return.store_policy e) n s=Some t /\ finished pol bias pc e t.

Lemma prefix pol bias pc e n s t : Step.run (Return.store_policy e) n s=Some t ->
 result pol bias pc e t -> result pol bias pc e s.
Proof.
 intros First (k & u & Rest & End);exists (n+k)%nat,u;split;[eapply Policy.run_append;eassumption|exact End].
Qed.

Lemma rejected_outputs pol bias pc e edge :
 (forall j,(j<8)%nat -> (j<BatchWindow.remaining e)%nat -> ~signature_accepts pol (HashLayout.row e j)) ->
 RejectExecution.post (bias+pc) e edge -> RejectExecution.post_with (ScoredChunk.outputs pol e) (bias+pc) e edge.
Proof.
 intros None Post.
 eapply RejectExecution.post_map;[|exact Post];intros m Zeros j J;exists false;split;[apply Zeros,J|split;[discriminate|]].
 pose proof (None j ltac:(lia) ltac:(lia)) as Bad;unfold HashLayout.row in Bad;now rewrite BatchWindow.own_row in Bad by lia.
Qed.

Lemma rejected pol bias pc e perm bank s edge :
 (exists n t,Machine.core.Access.run perm (Return.store_policy e) n s=Some t /\
    cursor_at e (RejectExecution.at_end edge) bank t) ->
 (forall j,(j<8)%nat -> (j<BatchWindow.remaining e)%nat -> ~signature_accepts pol (HashLayout.row e j)) ->
 RejectExecution.post (bias+pc) e edge -> result pol bias pc e s.
Proof.
 intros (n & t & Run & End) None Post;exists n,t;split;[exact (Permissions.run_erases _ _ _ _ _ Run)|].
 exists edge,bank;split;[exact End|].
 now apply rejected_outputs.
Qed.
End Window.
