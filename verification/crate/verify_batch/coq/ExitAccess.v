(* A scored window rejoins the parent at its jump to the status test.
   A continuing window reads no data. On return the five POPs and RET
   consume the 48 bytes ending just above the caller's return address. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarBytes
 sym.cursors.MappedFetch sym.cursors.WordSemantics sym.regions.MemoryGeometry.
From Machine.core Require State Step.
From Machine.core.theory Require Permissions Basics BlockAccess BlockWalk Policy Reads.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
From Machine Require sym.cursors.FetchAccess sym.cursors.CursorProgram.
From Machine Require sym.cursors.CursorSegment sym.cursors.ScalarWords.
From Ed25519Simd.VerifyBatch Require Import Return RejectFinish.
From Ed25519Simd.VerifyBatch Require ScoreContinue.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

From Ed25519Simd.VerifyBatch Require LeaveAccess.
Definition permissions := LeaveAccess.permissions.

Section Exit.
Variables (o pc:Z) (dst:Image.target->Z) (text:list Z) (e:cpu).
Hypotheses (shape:Image.matches pc dst text) (place:placement e)
 (fit:fits64 o (Z.of_nat(length text)))
 (apart:forall x,o<=x<o+Z.of_nat(length text) -> ~writable e x).
Local Notation perm:=(permissions o text (sp e)).
Local Notation writes:=(store_policy e).

Theorem scored p edge ks c : bound text -> available e (writable e) o text ->
 CursorProgram.at_cursor e (writable e) p ks c -> ip p=o+539 -> regs(machine p) 4%nat=Rows.frame e ->
 ScoreContinue.execute o text p=Some edge -> accounted e (writable e) (RejectExecution.at_end edge) ->
 exists n t,G.run perm writes n c=Some t /\ CursorProgram.at_cursor e (writable e) (RejectExecution.at_end edge) ks t.
Proof.
 intros Code Image [RIP [W [Paid R]]] PC SP Run End.
 destruct (CursorSegment.current Image Paid) as [Map _].
 pose proof (ScoreContinue.jump_step _ _ _ o (machine p) (carry p) shape) as J.
 destruct (CursorSegment.advance _ _ _ Image Paid PC J (Forall_nil _)) as [First PaidCont].
 set (cont:=LinkedRun.finish o p (State (Running 574) (machine p) (carry p),[])) in *.
 destruct (LeaveAccess.branch o text e fit apart 539 1%nat _ _ _ _ _
   ltac:(BlockAccess.decode_operands_from Image.local_code ltac:(destruct shape as [<- _];reflexivity);intros;apply BlockAccess.without_reads;repeat constructor)
   Map W (Tied o (State (Running 539) (machine p) (carry p)) ks c R (eq_trans RIP (f_equal Bits.w64 PC))) J)
   as (u & Step & U).
 unfold ScoreContinue.execute in Run;rewrite First in Run;cbn [bind] in Run.
 unfold RejectFinish.leave in Run.
 destruct (segment o text (exit_steps cont) cont) as [q|] eqn:Last;[|discriminate].
 injection Run as <-.
 assert (Edge:RejectExecution.at_end (RejectExecution.classify cont q)=q)
   by (unfold RejectExecution.classify;destruct (stopping cont);reflexivity).
 rewrite Edge in End|-*.
 assert (Mid:CursorProgram.at_cursor e (writable e) cont ks u) by
   exact (conj (tied_pc _ _ _ _ U) (conj W (conj PaidCont (tied_state _ _ _ _ U)))).
 destruct (LeaveAccess.returned o pc dst text e shape place fit apart cont q ks u Code Image Mid
    eq_refl SP Last End) as (v & Tail & Done).
 exists (1+exit_steps cont)%nat,v;split;[eapply Permissions.run_append;eassumption|exact Done].
Qed.
End Exit.
