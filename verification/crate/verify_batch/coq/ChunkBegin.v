(* The nonempty entry reaches the same loop header as a back edge. Its
   guard, pushes, register setup and two pointer spills read no data. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.WordSemantics
 sym.regions.WordBounds sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.regions.MemoryGeometry.
From Machine Require sym.cursors.CursorSegment sym.cursors.PreservedRegister sym.cursors.ScalarWords.
From Machine.core Require State.
From Machine.core.theory Require Access BlockAccess BlockWalk.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
From Machine Require sym.cursors.CursorProgram sym.cursors.FetchAccess.
From Ed25519Simd.VerifyBatch Require Import Policy Image Return.
From Ed25519Simd.VerifyBatch Require ChunkRestart ChunkStaging CallerSpills Prologue.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition permissions:=BlockAccess.text_only.

Theorem checked o pc dst text delta e s : Image.matches pc dst text -> Prologue.bound text ->
 ChunkRestart.code text delta -> placement e -> ChunkRows.readable e -> (0<Scatter.count e)%nat ->
 fits64 o (Z.of_nat(length text)) -> available e (writable e) o text ->
 related e (State.cf s) (State.kmasks s) s -> State.rip s=Bits.w64 o ->
 exists p t q,G.run (permissions o text) (store_policy e) 15 s=Some t /\
 CursorProgram.at_cursor e (writable e) p (State.kmasks s) t /\
 ChunkStaging.guarded o text e 0 (Scatter.count e) p q /\
 ChunkStaging.entry o delta e 0 (Scatter.count e) q.
Proof.
 intros Shape Code [Choose [Tail [Transfer [BP Decode]]]] Place Rows Live Fit [Map Apart] Rel IP.
 destruct (Prologue.execute o text e (State.cf s) Code Place Live)
   as (last & ws & Raw & Safe & Loc & SP & BX & Count & Globals).
 pose proof (CallerSpills.from_entry _ _ _ _ _ _ Code Place Live Raw) as [Saved Tables].
 pose proof (Prologue.stack_writable _ _ Safe) as Writes.
 pose proof (CallerSpills.guarded o text e (State.cf s) (proj1(CallerSpills.bound _ Code)) Place Live) as Guard.
 destruct (MappedFetch.run_split _ 2 13 _ _ _ Raw) as (mid & pre & tail & Test & Body & Log).
 rewrite Guard in Test;injection Test as <- <-;subst ws;cbn [app] in Writes.
 assert (Start:tied o (State (Running 0) e (State.cf s)) (State.kmasks s) s).
 { split;[exact Rel|change (State.rip s=Bits.w64(o+0));now rewrite Z.add_0_r]. }
 Local Ltac no_reads shape :=
   BlockAccess.decode_operands_from Image.local_code ltac:(destruct shape as [<- _];reflexivity);
   intros;apply BlockAccess.without_reads;repeat constructor.
 assert (Checked:forall off n st cf c v stores,
   BlockAccess.operands (permissions o text) (store_policy e) o text off n (fun _=>True) ->
   mapped (mem st) o text -> well_formed st -> tied o (State (Running off) st cf) (State.kmasks s) c ->
   run n (ScalarBytes.fetch o text) (State (Running off) st cf)=Some(v,stores) ->
   WriteTrace.confined (writable e) stores ->
   exists t,G.run (permissions o text) (store_policy e) n c=Some t /\ tied o v (State.kmasks s) t).
 { intros * Ops Image W At Run SafeWrites;eapply FetchAccess.block;
   [intro x;symmetry;apply store_policy_spec|exact Fit|exact Apart| |exact Ops|exact I|exact Image|
    exact W|exact At|exact Run|exact SafeWrites];intros j J;apply Access.within_spec;lia. }
 destruct (Checked 0 2%nat _ _ _ _ _ ltac:(no_reads Shape) Map (initial_cpu _ Place) Start Guard (Forall_nil _))
   as (u & First & Mid).
 destruct (Checked 9 13%nat (with_zf e false) (Some false) u last tail ltac:(no_reads Shape) Map (initial_cpu _ Place) Mid Body Writes)
   as (t & Rest & At).
 set (start:=initial o e (State.cf s)).
 destruct (@CursorSegment.advance e (writable e) o text 15 start 0 last tail (conj Map Apart)
   (initial_accounted _ _ _ _) ltac:(unfold start;cbn [initial ip];ring) Raw Writes) as [Run Paid].
 set (p:=LinkedRun.finish o start (last,tail)) in *.
 assert (W:well_formed(machine p)) by exact (ScalarWords.segment_wf o text 15 start p (initial_cpu _ Place) Run).
 assert (PC:ip p=o+offset Image.Choose) by (unfold p,LinkedRun.finish,absolute;cbn [ip];now rewrite Loc).
 assert (RBP:regs(cpu_state last) 5%nat=regs e 5%nat).
 { eapply PreservedRegister.run_keeps_at;[| |exact Raw];destruct Shape as [<- _];reflexivity. }
 destruct (ChunkStaging.checked_frame pc dst o text delta e 0 (Scatter.count e) p Shape Fit Decode Choose Tail Transfer BP
   Place Rows Live eq_refl Map Apart PC Paid W (conj SP Globals)
   ltac:(change (regs(cpu_state last) 3%nat=ChunkRows.base e 0);rewrite BX;unfold ChunkRows.base;ring)
   ltac:(change (regs(cpu_state last) 12%nat=Z.of_nat(Scatter.count e));rewrite Count;unfold Scatter.count;
     symmetry;apply Z2Nat.id,(initial_cpu _ Place)) (conj Saved RBP) Tables) as (q & Stage & Entry & _).
 exists p,t,q;split;[exact (Access.run_append _ _ 2 13 _ _ _ First Rest)|split;[|auto]].
 split;[rewrite PC;rewrite (tied_pc _ _ _ _ At);unfold ScalarSim.at_loc;now rewrite Loc|
   exact (conj W (conj Paid (tied_state _ _ _ _ At)))].
Qed.
