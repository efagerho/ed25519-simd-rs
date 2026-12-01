(* The register and output bytes
   here belong to the physical CPU after the scatter routine returns. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun.
From Machine.core Require State Step.
From Machine.core.theory Require Basics BlockWalk.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.CursorPath sym.cursors.CursorProgram.
From Ed25519Simd.VerifyBatch Require Import Policy Audit.
From Ed25519Simd.VerifyBatch Require ExitAccess ScatterAccess ScoredChunk ScatterCall WindowRun.
Local Open Scope Z_scope.

Definition scatter_permissions bias e:=ScatterAccess.permissions (bias+Zip215.ScatterBytes.address)
 (Rows.frame e+856) (Rows.frame e-8).

Theorem window {win:BatchWindow.t} run pol bias pc text e s : admissible pol bias pc text e ->
 Image.matches pc (destination pol) text -> DispatchBounds.bound pc text -> (0<BatchWindow.remaining e)%nat ->
 ScatterCall.by_run run pol bias pc e s ->
 exists n m reached returned,run n s=Some reached /\
 Machine.core.Access.run (scatter_permissions bias e) (Return.store_policy e) m reached=Some returned /\
 State.rip returned=Bits.w64(bias+pc+539) /\
 exists k final,Machine.core.Access.run (ExitAccess.permissions (bias+pc) text (Return.sp e)) (Return.store_policy e) k returned=Some final /\
 WindowRun.finished pol bias pc e final.
Proof.
 intros A Shape Bound N (n & t & p & bank & prior & mask & Run & At & Tail & Verdict).
 pose proof (BatchWindow.total e N) as Total;assert (Live:(0<Scatter.count e)%nat) by lia.
 destruct (batch_inputs _ _ _ _ _ A Live) as [P [_ [[Fit Sep] [_ [Idx _]]]]].
 pose (site:=LoadedImage.Environment P (callee_image _ _ _ _ _ A Live)).
 destruct (ScorePublish.publish_values _ _ _ _ _ _ _ _ _ Shape Bound site Fit (entry_text _ _ _ _ _ A) Sep N Idx Tail)
   as (back & edge & Returned & Result & Continue & Post).
 destruct (ScatterAccess.returned _ _ _ _ _ _ _ site At (Scattered.writes _ _ _ _ Result)
   (ScoreTail.target _ _ _ _ _ _ Tail) (proj1(proj2(ScoreTail.args _ _ _ _ _ _ Tail)))
   (ScoreTail.sp _ _ _ _ _ _ Tail) Returned) as (m & u & _ & Publish & Back).
 exists n,m,t,u;split;[exact Run|split;[exact Publish|split]].
 { rewrite (proj1 Back),(Scattered.target _ _ _ _ Result);apply Basics.w64_idem. }
 destruct Bound as [_ [_ [Exit Len]]].
 assert (PC:ip back=bias+pc+539).
 { rewrite (Scattered.target _ _ _ _ Result);apply Basics.w64_small.
   change (574<Z.of_nat(length text)) in Len;destruct Fit;lia. }
 destruct (ExitAccess.scored _ _ _ _ _ Shape P Fit Sep back edge bank u Exit
   (conj (entry_text _ _ _ _ _ A) Sep) Back PC (Scattered.stack _ _ _ _ Result) Continue (proj1 Post))
   as (k & v & Leave & End).
 exists k,v;split;[exact Leave|exists edge,bank;split;[exact End|]].
 eapply RejectExecution.post_map;[exact Verdict|exact Post].
Qed.

Definition permissions score bias pc text e:=Machine.core.theory.Permissions.join score
 (Machine.core.theory.Permissions.join (scatter_permissions bias e) (ExitAccess.permissions (bias+pc) text (Return.sp e))).

Corollary guarded_window {w:BatchWindow.t} score pol bias pc text e s : admissible pol bias pc text e ->
 Image.matches pc (destination pol) text -> DispatchBounds.bound pc text -> (0<BatchWindow.remaining e)%nat ->
 ScatterCall.by_run (Machine.core.Access.run score (Return.store_policy e)) pol bias pc e s ->
 exists n t,Machine.core.Access.run (permissions score bias pc text e) (Return.store_policy e) n s=Some t /\
 WindowRun.finished pol bias pc e t.
Proof.
 intros A Shape Bound N Call;destruct (window _ _ _ _ _ _ _ A Shape Bound N Call)
   as (k & m & mid & back & First & Scatter & _ & z & t & Return & End).
 exists (k+(m+z))%nat,t;split;[|exact End].
 eapply Machine.core.theory.Permissions.run_join;[exact First|eapply Machine.core.theory.Permissions.run_join;eassumption].
Qed.
