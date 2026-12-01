(* A window rejoins the parent at the status test.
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
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition permissions o (text:list Z) top:=G.Permissions
 (Permissions.within o (Z.of_nat(length text))) (Permissions.within (top-40) 48).

Section Exit.
Variables (o pc:Z) (dst:Image.target->Z) (text:list Z) (e:cpu).
Hypotheses (shape:Image.matches pc dst text) (place:placement e)
 (fit:fits64 o (Z.of_nat(length text)))
 (apart:forall x,o<=x<o+Z.of_nat(length text) -> ~writable e x).
Local Notation perm:=(permissions o text (sp e)).
Local Notation writes:=(store_policy e).
Local Notation guards:=(BlockAccess.operands perm writes o text).

Local Ltac decode := BlockAccess.decode_operands_from Image.local_code ltac:(destruct shape as [<- _];reflexivity).

Lemma epilogue : guards 587 7 (fun c=>State.reg c State.RSP=Rows.frame e).
Proof.
 decode;intros c SP;destruct (stack_ok _ place) as [[Lo Hi] _].
 eapply BlockAccess.add_rsp_reads;[exact SP|unfold Rows.frame,sp in *;lia|intros u Top].
 replace (Rows.frame e+960) with (sp e-40) in Top by (unfold Rows.frame,sp;lia).
 assert (Slot:forall a,sp e-40<=a -> a+8<=sp e+8 -> G.span_ok (G.readable perm) a 8=true).
 { intros;apply Permissions.span_within;cbn [Z.of_nat];lia. }
 do 5 (eapply BlockAccess.pop_reads;[discriminate|eassumption|lia|apply Slot;lia|intros ? ?]).
 split;[unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;apply Slot;lia|intros;exact I].
Qed.

Lemma branch off n st cf ks c last :
 guards off n (fun _=>True) -> mapped (mem st) o text -> well_formed st ->
 tied o (State (Running off) st cf) ks c ->
 run n (ScalarBytes.fetch o text) (State (Running off) st cf)=Some(last,[]) ->
 exists t,G.run perm writes n c=Some t /\ tied o last ks t.
Proof.
 intros Data Map W At Run;eapply FetchAccess.block;
   [intro x;symmetry;apply store_policy_spec|exact fit|exact apart| |exact Data|exact I|
    exact Map|exact W|exact At|exact Run|constructor].
 intros j J;apply Permissions.within_spec;lia.
Qed.

Lemma leave p ks c t : bound text -> mapped (mem(machine p)) o text -> well_formed(machine p) ->
 regs(machine p) 4%nat=Rows.frame e -> tied o (State (Running 574) (machine p) (carry p)) ks c ->
 Step.run writes (exit_steps p) c=Some t -> G.run perm writes (exit_steps p) c=Some t.
Proof.
 intros [Status [More _]] Map W SP Start.
 assert (Finish:forall st cf v,mapped (mem st) o text -> well_formed st -> regs st 4%nat=Rows.frame e ->
   tied o (State (Running 587) st cf) ks v -> Step.run writes 7 v=Some t -> G.run perm writes 7 v=Some t).
 { intros st cf v Image WF Ptr At Run.
   eapply BlockAccess.run_symbol;[exact (rd_image WF (tied_state _ _ _ _ At) Image)|exact fit|
     | |exact epilogue|exact (tied_pc _ _ _ _ At)| |exact Run].
   - intros j J;apply Bool.not_true_is_false;intro X;apply (apart (o+Z.of_nat j) ltac:(lia)),store_policy_spec,X.
   - intros j J;apply Permissions.within_spec;lia.
   - change (State.reg v State.RSP=Rows.frame e);rewrite (rd_reg _ _ _ _ WF (tied_state _ _ _ _ At));exact Ptr. }
 destruct (branch 574 2%nat _ _ _ _ _
   ltac:(decode;intros;apply BlockAccess.without_reads;repeat constructor)
   Map W Start (status_step o text _ _ Status)) as (u & Test & U).
 unfold exit_steps;destruct (regs(machine p) 0%nat mod 2^32=?0) eqn:Zero.
 - intro Raw;destruct (Policy.run_prefix writes 7 2 c t Raw) as (v & First & Rest).
   rewrite (Permissions.run_erases _ _ _ _ _ Test) in First;injection First as <-.
   exact (Permissions.run_append _ _ 2 7 _ _ _ Test (Finish (with_zf (machine p) true) _ _ Map W SP U Rest)).
 - destruct (branch 578 2%nat (with_zf (machine p) false) _ _ _ _
     ltac:(decode;intros;apply BlockAccess.without_reads;repeat constructor)
     Map W U (more_step o text _ _ More)) as (v & Count & V).
   pose proof (Permissions.run_append _ _ _ _ _ _ _ Test Count) as Both;change (G.run perm writes 4 c=Some v) in Both.
   cbn [with_zf regs] in V;destruct (word(regs(machine p) 12%nat)=?0).
   + intro Raw;destruct (Policy.run_prefix writes 7 4 c t Raw) as (mid & First & Rest).
     rewrite (Permissions.run_erases _ _ _ _ _ Both) in First;injection First as <-.
     exact (Permissions.run_append _ _ 4 7 _ _ _ Both (Finish (with_zf (with_zf (machine p) false) true) _ _ Map W SP V Rest)).
   + intro Run;rewrite (Permissions.run_erases _ _ _ _ _ Both) in Run;injection Run as <-;exact Both.
Qed.
Theorem returned p q ks c : bound text -> available e (writable e) o text ->
 CursorProgram.at_cursor e (writable e) p ks c -> ip p=o+574 -> regs(machine p) 4%nat=Rows.frame e ->
 RejectFinish.leave o text p=Some q -> accounted e (writable e) q ->
 exists t,G.run perm writes (exit_steps p) c=Some t /\ CursorProgram.at_cursor e (writable e) q ks t.
Proof.
 intros Code Im Cur PC SP Run End;pose proof Cur as [RIP [W [Paid R]]].
 destruct (CursorProgram.counted _ _ writes _ _ _ _ _ _ _ (fun x=>proj2(store_policy_spec e x))
   fit Im Cur End Run) as (v & Raw & Done).
 exists v;split;[|exact Done]. apply (leave p ks c v Code (proj1(CursorSegment.current Im Paid)) W SP);[|exact Raw].
 split;[exact R|change (State.rip c=Bits.w64(o+574));now rewrite RIP,PC].
Qed.
End Exit.
