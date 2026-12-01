(* Enter the ZIP-215 scorer on the live SHA return and check its verdict. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds core.theory.WriteTrace.
From Machine.core Require State Step.
From Machine.core.theory Require Permissions Basics.
From Machine Require Import sym.cursors.Related sym.cursors.CursorPath.
From Machine Require sym.cursors.CursorProgram sym.cursors.StateView sym.cursors.FetchSim.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require ScoreArgumentAccess LinkedCore ScatterCall ScoreStart ScoreCall ZipScoreCore.

Local Open Scope Z_scope.
Section Scorer.
Context {window:BatchWindow.t}.
Variables (pol:Equations.policy) (bias pc:Z) (text:list Z) (e:cpu).
Hypotheses (adm:admissible pol bias pc text e) (live:(0<Scatter.count e)%nat).
Local Notation policy:=(Return.store_policy e).
Local Notation allowed:=(Return.writable e).
Let permit x:=proj2(Return.store_policy_spec e x).

Definition permissions:=match pol with
 | Equations.Zip215=>ScoreAccess.permissions bias e end.

Definition scoring s:=ScatterCall.by_run (Machine.core.Access.run permissions policy) pol bias pc e s.

Theorem scorer history before child k c : (0<BatchWindow.remaining e)%nat -> HashLayout.active pol e ->
 ScoreCall.entered pol bias pc e history before child -> cursor_at e child k c ->
 scoring c.
Proof.
 intros N Active Child Cur;destruct (batch_inputs _ _ _ _ _ adm live) as [P _].
 pose (site:=LoadedImage.Environment P (callee_image _ _ _ _ _ adm live)).
 destruct (ScoreStart.from_entry _ _ _ _ _ _ _ site Child) as [q [_ Ready]].
 destruct (ScoreStart.prologue _ _ _ _ _ _ _ _ Ready) as (f & Save & Frame & Go & Result).
 destruct (LinkedCore.segments _ _ _ site _ _ 9 (length(ScoreStart.path pol)) _ _ _ _ _ (ScoreSetup.image pol)
   Cur (ScoreStart.writes _ _ _ _ _ Result) Save Go) as (u & Run & At).
 pose proof (ScoreAccess.prologue _ _ _ _ _ _ _ site Cur (ScoreCall.target _ _ _ _ _ _ _ Child) Run) as Checked.
 unfold scoring,permissions;destruct pol.
 - eapply ScatterCall.prefix;[apply Machine.core.theory.Permissions.run_append|exact (ScoreAccess.zip_entry _ _ _ _ _ Checked)|].
   exact (ZipScoreCore.scoring _ _ _ _ adm site _ _ _ _ _ _ N Ready At).
Qed.

Definition handoff t:=exists child,
 Machine.core.Access.run (ScoreArgumentAccess.permissions (bias+pc) text (Rows.frame e)) policy 15 t=Some child /\
 scoring child.

Lemma launch prior bank t : (0<BatchWindow.remaining e)%nat -> HashLayout.active pol e -> ScoreSetup.bound pol pc text ->
 ScoreInputs.inputs pol e (machine prior) -> ip prior=bias+pc+458 -> regs(machine prior) 4%nat=Rows.frame e ->
 cursor_at e prior bank t ->
 (forall j,(j<8)%nat -> HashLayout.eligible pol e j ->
 Scalar.ScalarSpec.lane_input (ByteRanges.buffer_words (mem(machine prior)) (Rows.frame e)) j=
 Signature.little_endian (SHA512.Spec.sha512 (Signature.r_bytes(HashLayout.row e j)++Signature.key_bytes(HashLayout.row e j)++Signature.message(HashLayout.row e j)))) ->
 handoff t.
Proof.
 intros N Active Scorer Data PC SP [IP [WF [Paid Rel]]] Digest.
 destruct (batch_inputs _ _ _ _ _ adm live) as [P [_ [[Range Away] _]]].
 pose (site:=LoadedImage.Environment P (callee_image _ _ _ _ _ adm live)).
 pose proof (entry_text _ _ _ _ _ adm) as Map.
 destruct (ScoreCall.from_return _ _ _ _ _ _ Scorer site Range Map Away Data PC SP WF Paid Digest)
   as (start & Send & Enter).
 pose proof (ScoreCall.writes _ _ _ _ _ _ _ Enter) as ChildPaid.
 assert (Safe:forall ws,log start=log prior++ws -> confined allowed ws).
 { intros ws Eq;pose proof (proj1 ChildPaid) as Bounds;rewrite Eq in Bounds;now apply Forall_app in Bounds as [_ Bounds]. }
 destruct (FetchSim.segment_sim policy allowed permit (bias+pc) text 15 prior start bank t
   Range Away Send Safe (image_after _ _ _ _ _ Paid Map Away) WF Rel IP) as (u & Steps & R & At).
 exists u;split.
 - eapply (ScoreArgumentAccess.run pol bias pc text e t u Scorer P Range Away);[|now rewrite <-PC| |exact Steps].
   + exact (rd_image WF Rel (image_after _ _ _ _ _ Paid Map Away)).
   + now rewrite (rd_reg _ _ _ _ WF Rel).
 - exact (scorer _ _ _ _ _ N Active Enter (conj At (conj (ScoreCall.words _ _ _ _ _ _ _ Enter) (conj ChildPaid R)))).
Qed.
End Scorer.
