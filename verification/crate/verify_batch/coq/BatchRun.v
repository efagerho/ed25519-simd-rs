(* Every iteration starts at the CPU returned by the last iteration. Earlier
   output positions are protected even when the caller permutes the indices. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarWords.
From Machine.core Require Bits State Step.
From Machine.core.theory Require GuardedRun.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.CursorProgram.
From Ed25519Simd.VerifyBatch Require Import Policy Audit Return.
From Ed25519Simd.VerifyBatch Require ChunkBegin ChunkRestart ChunkScreen DecoderCore ScalarCall ScalarRejectAccess ScreenCoverage BatchAccess.
Local Open Scope Z_scope.

Definition prefix_at pol e n m:=Scatter.prefix e pol n (fun j=>m(output e+Z.of_nat j)).

Lemma append_window pol e first n p q:(first+n=Scatter.count e)%nat -> (0<n)%nat ->
 prefix_at pol e first (mem(machine p)) ->
 (forall i,(i<first)%nat -> mem(machine q)(output e+Z.of_nat(Scatter.position e i))=
    mem(machine p)(output e+Z.of_nat(Scatter.position e i))) ->
 @ScoredChunk.outputs (BatchWindow.at_memory first (mem(machine p))) pol e (mem(machine q)) ->
 prefix_at pol e (first+Nat.min n 8) (mem(machine q)).
Proof.
 intros T N Old Same New i I;destruct (lt_dec i first) as [Earlier|Current].
 - rewrite Same by exact Earlier;apply Old,Earlier.
 - set(w:=BatchWindow.at_memory first (mem(machine p))) in *.
   assert (J:(i-first<Nat.min (@BatchWindow.remaining w e) 8)%nat)
     by (rewrite BatchWindow.rest;change (i-first<Nat.min (Scatter.count e-first) 8)%nat;lia).
   specialize(New (i-first)%nat J);change (@BatchWindow.first w) with first in New.
   now replace (first+(i-first))%nat with i in New by lia.
Qed.

Definition exit e q:=accounted e (Return.writable e) q /\ ByteRanges.byte_memory (mem(machine q)) /\ regs(machine q) 0%nat=1 /\
 ip q=ByteRanges.read_word (mem e) (Return.sp e) /\ regs(machine q) 4%nat=Return.sp e+8 /\ RejectFinish.callee_saved e (machine q).

Section Batch.
Variables (pol:Equations.policy) (bias pc:Z) (text:list Z) (e:cpu).
Hypotheses (adm:admissible pol bias pc text e) (shape:Image.matches pc (destination pol) text)
 (bound:DispatchBounds.bound pc text) (scorer:ScoreSetup.bound pol pc text)
 (restart:ChunkRestart.code text (destination pol Image.Prepare-pc)).
Local Notation run:=(GuardedRun.execution (BatchAccess.requests pol bias pc text e) (Return.store_policy e)).

Lemma advance first n p q:(first+n=Scatter.count e)%nat ->
 @RejectExecution.post_with (BatchWindow.at_memory first (mem(machine p))) (@ScoredChunk.outputs (BatchWindow.at_memory first (mem(machine p))) pol e) (bias+pc) e (RejectExecution.NextChunk q) ->
 (8<n)%nat /\ exists next,ChunkStaging.guarded (bias+pc) text e (first+8)%nat (n-8)%nat q next /\
      ChunkStaging.entry (bias+pc) (destination pol Image.Prepare-pc) e (first+8) (n-8) next /\
      preserved (BatchWindow.output_byte e) (mem(machine q)) (mem(machine next)).
Proof.
 intros Total Post;set(w:=BatchWindow.at_memory first (mem(machine p))).
 assert (N:@BatchWindow.remaining w e=n) by (rewrite BatchWindow.rest;change (Scatter.count e-first=n)%nat;lia).
 pose proof Post as [_ [_ [_ [Long _]]]];change (8<@BatchWindow.remaining w e)%nat in Long;rewrite N in Long;split;[exact Long|].
 destruct(batch_inputs _ _ _ _ _ adm ltac:(lia)) as [P [[Read _] [[Fit Sep] _]]].
 rewrite <-N;destruct(@ChunkRestart.checked_frame w pc (destination pol) (bias+pc) text _ e q _ shape Fit restart P Read (entry_text _ _ _ _ _ adm) Sep Post) as [v [Run [Entry Frame]]];exists v;auto.
Qed.

Lemma one {w:BatchWindow.t} p ks s : (0<BatchWindow.remaining e)%nat ->
 ChunkStaging.entry (bias+pc) (destination pol Image.Prepare-pc) e BatchWindow.first (BatchWindow.remaining e) p ->
 (forall x,BatchWindow.earlier e x -> mem(machine p) x=BatchWindow.before x) ->
 cursor_at e p ks s -> exists n t,run n s t /\ WindowRun.finished pol bias pc e t.
Proof.
 intros N St Earlier [IP [_ [_ R]]];pose proof (BatchWindow.total e N) as Total.
 assert (Full:(0<Scatter.count e)%nat) by lia.
 destruct (batch_inputs _ _ _ _ _ adm Full) as [Place [[_ Slices] _]].
 assert (Target:destination pol Image.Prepare=BatchScalar.first_symbol pol) by (destruct pol;reflexivity);rewrite Target in St.
 destruct (ScalarCall.through_window _ _ _ _ _ _ _ (LoadedImage.Environment Place (callee_image _ _ _ _ _ adm Full))
   N ltac:(intros j J;exact (proj1(proj2(Slices j J)))) St Earlier R IP)
   as (scalar & k & t & bank & _ & Post & W & Body & Tr & At & _).
 assert (Before:run k s t) by (eapply GuardedRun.checked;[apply BatchAccess.scalar,ScalarRejectAccess.scalar,N|exact Body]).
 assert (Cur:cursor_at e scalar bank t) by exact (conj At (conj W (conj (proj1(proj2(proj2 Post))) Tr))).
 destruct (ChunkScreen.checked _ _ _ _ _ _ bank adm bound N Post (fun _=>W)) as [Digits [Decode Reject]].
 destruct (Z.eq_dec (regs(machine scalar) 0%nat mod 2^32) 0) as [Zero|Valid].
 - destruct (Reject Zero) as (edge & Exit & Result).
   destruct (Exit _ _ _ shape Cur) as (m & u & Steps & End).
   exists (k+m)%nat,u;split.
   + eapply GuardedRun.append;[exact Before|eapply GuardedRun.checked;[apply BatchAccess.scalar,ScalarRejectAccess.rejection|exact Steps]].
   + exists edge,bank;split;[exact End|apply WindowRun.rejected_outputs;[|exact Result]].
     intros j J Live;unfold HashLayout.row;rewrite BatchWindow.own_row by exact Live.
     exact (ScalarInputs.zero_rejects pol e _ Digits Zero j J Live).
 - destruct (Decode Valid) as (d & Enter & Entry & Handoff & trace & Seen & Check & Frame & RejectGroup).
   destruct (DecoderCore.window_done _ _ _ _ _ adm Full (ChunkScreen.decoder_aligned _ _ _ _ _ adm Full)
     scalar bank t d trace shape bound scorer N Digits Handoff Frame Cur Valid Enter Entry Seen Check RejectGroup)
     as (m & u & Tail & Guard & End).
   exists (k+m)%nat,u;split;[|exact End];eapply GuardedRun.append;[exact Before|split;[exact (Access.run_erases _ _ _ _ _ Tail)|]].
   intros perm [[Bad|Bad]| ->].
   + exfalso;apply Valid;exact (ScalarInputs.mask_zero e _ N Digits Bad).
   + assert (Zero:regs(machine(EligibleLanes.stopped trace)) 14%nat=0).
     { destruct (Z.eq_dec (regs(machine(EligibleLanes.stopped trace)) 14%nat) 0) as [Z|Active];[exact Z|].
       destruct (proj1(EligibleLanes.live_branch _ _ _ _ _ (proj2 Check)) Active) as (j & J & On).
       apply HashLayout.candidate in On;exfalso;exact (Bad _ (BatchWindow.live_row e j N) On). }
     destruct (ScreenCoverage.screening pol bias pc text e N) as [Fetch Read].
     exact (Access.run_weaken_permissions _ _ _ _ Fetch Read _ _ (Guard Zero)).
   + exact (BatchAccess.window _ _ _ _ _ _ _ _ N Tail).
Qed.

Lemma loop n : forall first p ks s,(0<n)%nat -> (first+n=Scatter.count e)%nat ->
 ChunkStaging.entry (bias+pc) (destination pol Image.Prepare-pc) e first n p ->
 prefix_at pol e first (mem(machine p)) -> cursor_at e p ks s ->
 exists steps t last bank,run steps s t /\ cursor_at e last bank t /\
 exit e last /\ prefix_at pol e (Scatter.count e) (mem(machine last)).
Proof.
 induction n using lt_wf_ind;intros first p ks s Live Total St Prior At.
 set(w:=BatchWindow.at_memory first (mem(machine p))).
 assert (N:@BatchWindow.remaining w e=n) by (rewrite BatchWindow.rest;change (Scatter.count e-first=n)%nat;lia).
 destruct (@one w p ks s ltac:(lia) ltac:(rewrite N;exact St) ltac:(intros;reflexivity) At)
   as (k & t & Steps & [q|back] & bank & End & Post).
 all: destruct (batch_inputs _ _ _ _ _ adm ltac:(lia)) as [P [_ [_ [_ [Idx _]]]]].
 - destruct Post as [Paid [[OK Values] [Bytes [Short Frame]]]].
   exists k,t,q,bank;split;[exact Steps|split;[exact End|split]].
   + exact (conj Paid (conj Bytes (conj OK (@RejectExecution.end_abi w _ _ _ Frame)))).
   + change (@BatchWindow.remaining w e<=8)%nat in Short;rewrite N in Short.
     replace (Scatter.count e) with (first+Nat.min n 8)%nat by lia.
     apply (append_window pol e first n p q Total Live Prior);[|exact Values].
     destruct first as [|i];[intros;lia|].
     destruct Frame as [_ Saved];exact (@BatchWindow.previous w e _ P Idx ltac:(change (S i<=Scatter.count e)%nat;lia) Saved).
 - destruct (advance first n p back Total Post) as (Long & next & Go & Entry & Frame).
   cbn [RejectExecution.at_end] in End.
   destruct (Go _ _ End) as (v & Stage & Next).
   destruct Post as [_ [[_ Values] [_ [_ [_ [_ [_ [_ [[Saved _] _]]]]]]]]].
   pose proof (append_window pol e first n p back Total Live Prior
     (@BatchWindow.previous w e _ P Idx ltac:(change (first<=Scatter.count e)%nat;lia) Saved) Values) as Out.
   assert (Prefix:prefix_at pol e (first+8) (mem(machine next))).
   { intros i I;rewrite Frame;[apply Out;lia|].
     specialize (proj1 Idx i ltac:(lia)) as Range;unfold BatchWindow.output_byte,Return.span;lia. }
   destruct (H (n-8)%nat ltac:(lia) (first+8)%nat next bank v ltac:(lia) ltac:(lia) Entry Prefix Next)
     as (z & u & last & msk & Tail & Q).
   exists (k+(ChunkRows.length (n-8)+42+z))%nat,u,last,msk;split;[|exact Q].
   eapply GuardedRun.append;[exact Steps|eapply GuardedRun.append;[|exact Tail]].
   eapply GuardedRun.checked;[apply BatchAccess.scalar;apply (ScalarRejectAccess.staging pol bias pc text e (first+8)%nat (n-8)%nat);lia|exact Stage].
Qed.

Theorem live s : (0<Scatter.count e)%nat ->
 Prologue.bound text ->
 related e (State.cf s) (State.kmasks s) s -> State.rip s=Bits.w64(bias+pc) ->
 exists n t q ks,run n s t /\ cursor_at e q ks t /\
 exit e q /\ prefix_at pol e (Scatter.count e) (mem(machine q)).
Proof.
 intros N Prologue Rel IP;destruct (batch_inputs _ _ _ _ _ adm N) as [P [[Read _] [[Fit Sep] _]]].
 destruct (ChunkBegin.checked _ _ _ _ _ _ _ shape Prologue restart P Read N Fit
   (conj (entry_text _ _ _ _ _ adm) Sep) Rel IP) as (header & t & p & Intro & At & Staging & Entry).
 destruct (Staging _ _ At) as (v & Staged & Cur).
 destruct (loop (Scatter.count e) 0%nat p _ v N eq_refl Entry ltac:(intros i I;lia) Cur)
   as (m & u & q & ks & Run & End).
 exists (15+(ChunkRows.length (Scatter.count e)+42+m))%nat,u,q,ks;split;[|exact End].
 eapply GuardedRun.append;[eapply GuardedRun.checked;[apply BatchAccess.scalar,ScalarRejectAccess.entry|exact Intro]|].
 eapply GuardedRun.append;[|exact Run];eapply GuardedRun.checked;[apply BatchAccess.scalar;apply (ScalarRejectAccess.staging pol bias pc text e 0 (Scatter.count e));lia|exact Staged].
Qed.
End Batch.
