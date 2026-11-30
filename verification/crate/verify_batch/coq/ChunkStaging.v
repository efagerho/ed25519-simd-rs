From Machine Require sym.cursors.CursorSegment.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds sym.cursors.WordSemantics sym.cursors.ScalarBytes
 sym.cursors.MappedFetch sym.cursors.ScalarWords sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry core.theory.WriteTrace.
From Machine Require sym.cursors.PreservedRegister.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
From Machine Require sym.cursors.FetchAccess sym.cursors.CursorProgram.
From Ed25519Simd.VerifyBatch Require Import Policy Rows Image Return TailWrites CallerSpills.
From Ed25519Simd.VerifyBatch Require ChunkRows StagedRows StageAccess StageSelection.
Local Open Scope Z_scope.
Definition guarded o text e first n p q := forall ks c,
 CursorProgram.at_cursor e (writable e) p ks c -> exists u,
 Machine.core.Access.run (StageAccess.permissions o text
   (StageSelection.ranges (ChunkRows.base e first) n (Rows.frame e)))
   (store_policy e) (ChunkRows.length n+42) c=Some u /\ CursorProgram.at_cursor e (writable e) q ks u.
Record entry o delta e first n q:Prop:=Entry {
 target:ip q=word(o+delta); paid:accounted e (writable e) q; valid:well_formed(machine q);
 stack:regs(machine q) 4%nat=Rows.frame e-8; return_slot:read_word(mem(machine q))(Rows.frame e-8)=word(o+offset Prepared);
 matrix:StagedRows.original_bytes e first n (mem(machine q));
 metadata:StagedRows.indices e first n (mem(machine q));
 arguments:regs(machine q) 6%nat=Rows.frame e+512 /\ regs(machine q) 1%nat=Rows.frame e+768 /\
   regs(machine q) 7%nat=scratch e /\ regs(machine q) 2%nat=regs e 8%nat;
 globals:Prologue.context_registers e (machine q);
 remaining:regs(machine q) 12%nat=Z.of_nat(n-8);
 descriptor_cursor:(8<n)%nat -> regs(machine q) 3%nat=ChunkRows.base e (first+8);
 saved:CallerSpills.saved_caller e (machine q); tables:CallerSpills.table_arguments e (mem(machine q))
}.

Definition preserves_bp text := (Z.of_nat(List.length text)<?2^32) &&
 PreservedRegister.checks_at 5 text 56 46 && PreservedRegister.checks_at 5 text 56 132.
Theorem checked_frame pc dst o text delta e first n p : Image.matches pc dst text ->
 fits64 o (Z.of_nat(List.length text)) -> StageAccess.bound text delta -> ChunkRows.Selection.bound text -> TailWrites.bound text -> StageWrites.bound text delta ->
 preserves_bp text=true -> placement e -> ChunkRows.readable e -> (0<n)%nat -> (first+n=Scatter.count e)%nat ->
 mapped (mem e) o text -> (forall x,o<=x<o+Z.of_nat(List.length text) -> ~writable e x) ->
 ip p=o+offset Choose -> accounted e (writable e) p -> well_formed(machine p) ->
 caller_registers e (machine p) -> regs(machine p) 3%nat=ChunkRows.base e first -> regs(machine p) 12%nat=Z.of_nat n ->
 CallerSpills.saved_caller e (machine p) -> CallerSpills.table_arguments e (mem(machine p)) ->
 exists q,guarded o text e first n p q /\ entry o delta e first n q /\
 preserved (Return.span (output e) (Z.of_nat(Scatter.count e))) (mem(machine p)) (mem(machine q)).
Proof.
 intros Shape Fit Decode Choose Tail Transfer BP P Read Live N Map Sep PC Paid W Caller BX Count [Saved OldBP] Tables.
 set(s:=machine p) in *.
 assert (Outside:preserved (fun x=>~writable e x) (mem e) (mem s)) by (intros x X;rewrite (proj2 Paid);apply (WriteTrace.frame _ _ (proj1 Paid)),X).
 destruct(ChunkRows.choose o text e first n s (LinkedRun.carry p) Choose Tail P Read Live N Caller BX Count (proj2(proj2 W)) Outside)
   as [t [cf [ws [Select [Safe S]]]]].
 destruct(StagedRows.transfer o text delta e first n s t cf Transfer P S Saved Tables)
   as [v [w [Body [Writes [ABI _ Bytes Indices Id Scratch Slots Table Next]]]]].
 destruct ABI as [Dest [Top [Ret [SI [CX [DI [Out Left]]]]]]].
 pose proof(run_append _ _ _ _ _ Select _ _ _ Body) as Total;assert(Conf:confined (writable e)(ws++w)) by (apply Prologue.stack_writable,Forall_app;auto).
 destruct(CursorSegment.advance o text _ (conj Map Sep) Paid PC Total Conf) as [Run Done].
 set(q:=LinkedRun.finish o p (v,ws++w)) in *.
 exists q;split.
 { intros ks c Cur.
   set(perm:=StageAccess.permissions o text (StageSelection.ranges (ChunkRows.base e first) n (Rows.frame e))).
   assert (Checks:FetchAccess.checked perm (store_policy e) (writable e) o text
     (ChunkRows.length n+42) (State (Running 56) s (LinkedRun.carry p))).
   { apply FetchAccess.checked_append;[exact Sep| |].
     - eapply StageSelection.choose;[exact Shape|exact P|exact Fit|exact Sep|exact Read|exact Live|exact N|
         exact Choose|exact Tail|exact (proj1 Caller)|exact BX|exact Count].
     - intros mid own R;change (offset Image.Choose) with 56 in Select;rewrite Select in R;injection R as <- <-.
       eapply StageSelection.staged;[exact P|exact Fit|exact Sep|exact Decode|exact S]. }
   exact (CursorProgram.checked_counted _ _ _ _ _ _ _ _ _ _ _ Checks (conj Map Sep) PC Total Conf ks c Cur). }
 split.
 2:{ intros x X;change (mem(cpu_state v) x=mem s x).
     rewrite (steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ Total)).
     apply (WriteTrace.frame (Prologue.stack_region e));[apply Forall_app;auto|].
     destruct(out_stack _ P);unfold Prologue.stack_region,span,disjoint in *;lia. }
 constructor.
 - change (absolute o v=word(o+delta));unfold absolute;rewrite Dest;ring.
 - exact Done.
 - exact (segment_wf _ _ _ _ _ W Run).
 - exact Top.
 - exact Ret.
 - exact Bytes.
 - exact Indices.
 - exact (conj SI (conj CX (conj DI Id))).
 - exact(conj Scratch Out).
 - exact Left.
 - intro More;change (regs(cpu_state v) 3%nat=ChunkRows.base e (first+8));rewrite (Next More);unfold ChunkRows.base;rewrite Nat2Z.inj_add.
   destruct Read as [[Lo Hi] _];unfold fits64,word64 in *;rewrite word_fits by (unfold word64;lia);ring.
 - split;[exact Slots|].
   apply Bool.andb_true_iff in BP as [B Short];apply Bool.andb_true_iff in B as [Size Full];apply Z.ltb_lt in Size.
   assert (B:PreservedRegister.checks_at 5 text 56 (ChunkRows.length n+42)=true) by (unfold ChunkRows.length;destruct (n<?8)%nat;[exact Short|exact Full]).
   exact(eq_trans (PreservedRegister.run_keeps_at 5 o text Size _ _ s (LinkedRun.carry p) v _ B Total) OldBP).
 - exact Table.
Qed.
