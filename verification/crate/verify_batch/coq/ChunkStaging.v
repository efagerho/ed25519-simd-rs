From Machine Require sym.cursors.CursorSegment.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds sym.cursors.WordSemantics sym.cursors.ScalarBytes
 sym.cursors.MappedFetch sym.cursors.ScalarWords sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry core.theory.WriteTrace.
From Machine Require sym.cursors.PreservedRegister.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
From Machine Require sym.cursors.FetchAccess sym.cursors.CursorProgram sym.cursors.CoreWrites sym.cursors.StateView.
From Machine.core Require State.
From Machine.core.theory Require Permissions Basics Symbolic.
From Ed25519Simd.VerifyBatch Require Import Policy Rows Image Return TailWrites CallerSpills.
From Ed25519Simd.VerifyBatch Require ChunkRows StagedRows StageAccess StageSelection SelectionNative.
Local Open Scope Z_scope.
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

(* From any core state at the cursor [p], one checked run stages the window
   and reaches the call. The cursor it reaches is read from the core state
   the run ends in, so it is chosen after that state. *)
Definition guarded o text delta e first n p := forall ks c,
 CursorProgram.at_cursor e (writable e) p ks c -> exists u q bank,
 Machine.core.Access.run (StageAccess.permissions o text
   (StageSelection.ranges (ChunkRows.base e first) n (Rows.frame e)))
   (store_policy e) (ChunkRows.length n+42) c=Some u /\ CursorProgram.at_cursor e (writable e) q bank u /\
 entry o delta e first n q /\
 preserved (Return.span (output e) (Z.of_nat(Scatter.count e))) (mem(machine p)) (mem(machine q)).

Definition preserves_bp text := (Z.of_nat(List.length text)<?2^32) &&
 PreservedRegister.checks_at 5 text 56 46 && PreservedRegister.checks_at 5 text 56 132.
Theorem checked_frame pc dst o text delta e first n p : Image.matches pc dst text ->
 fits64 o (Z.of_nat(List.length text)) -> StageAccess.bound text delta -> ChunkRows.Selection.bound text -> StageWrites.bound text delta ->
 preserves_bp text=true -> placement e -> ChunkRows.readable e -> (0<n)%nat -> (first+n=Scatter.count e)%nat ->
 mapped (mem e) o text -> (forall x,o<=x<o+Z.of_nat(List.length text) -> ~writable e x) ->
 ip p=o+offset Choose -> accounted e (writable e) p -> well_formed(machine p) ->
 caller_registers e (machine p) -> regs(machine p) 3%nat=ChunkRows.base e first -> regs(machine p) 12%nat=Z.of_nat n ->
 CallerSpills.saved_caller e (machine p) -> CallerSpills.table_arguments e (mem(machine p)) ->
 guarded o text delta e first n p.
Proof.
 intros Shape Fit Decode Choose Transfer BP P Read Live N Map Sep PC Paid W Caller BX Count [Saved OldBP] Tables ks c Cur.
 set(s:=machine p) in *.
 set(perm:=StageAccess.permissions o text (StageSelection.ranges (ChunkRows.base e first) n (Rows.frame e))).
 set(f:=Rows.frame e);set(base:=ChunkRows.base e first).
 pose proof(ChunkRows.bounds e first n Read Live ltac:(lia)) as [RowFit Away];fold base f in RowFit,Away.
 pose proof Read as [_ Borrowed];destruct(stack_ok _ P) as [[Low High] _].
 assert (FF:fits64 f 960) by (unfold fits64,f,Rows.frame,sp in *;lia).
 assert (Outside:preserved (fun x=>~writable e x) (mem e) (mem s)) by (intros x X;rewrite (proj2 Paid);apply (WriteTrace.frame _ _ (proj1 Paid)),X).
 pose proof(CoreWrites.entry_reg _ _ _ _ _ Cur) as Reg;pose proof(CoreWrites.entry_byte _ _ _ _ _ Cur) as Byte.
 fold s in Reg,Byte.
 (* The selection runs on the core state at the cursor. *)
 destruct (CoreWrites.adapt e (writable e) perm (store_policy e) p ks (ChunkRows.length n)
   (fun c=>Program.loaded c o text /\ State.rip c=Bits.w64(o+56) /\ State.reg c State.RSP=f /\
      State.reg c State.RBX=base /\ State.reg c State.R12=Z.of_nat n)
   (fun c t=>State.rip t=Bits.w64(o+82) /\ SelectionNative.selected f base n c t)
   (fun x X=>proj1 (store_policy_spec e x) X)) with (c:=c) as (t & ws & Select & [End Sel] & Cur1).
 { intros a (M & A & S & B & C).
   apply (SelectionNative.choose perm (store_policy e) o text f base n (SelectionNative.linked _ _ _ Shape) Fit);
     try assumption.
   - intros j J;apply Bool.not_true_is_false;intro Hit;apply (Sep (o+Z.of_nat j) ltac:(lia));now apply store_policy_spec.
   - intros j J;apply Permissions.within_spec;lia.
   - intros x X;change (RegionAccess.in_regions (StageSelection.ranges base n f) x=true).
     apply (RegionAccess.byte_region _ base (40*ChunkRows.active n));[left;reflexivity|exact X].
   - intros x X;apply store_policy_spec;left;unfold span,f,Rows.frame,sp in *;lia.
   - unfold disjoint in Away;lia. }
 { exact Cur. }
 { split;[exact (CoreWrites.entry_loaded _ _ _ _ _ Cur o text (conj Map Sep))|].
   split;[rewrite (proj1 Cur),PC;reflexivity|].
   split;[exact (eq_trans (Reg State.RSP) (proj1 Caller))|split;[exact (eq_trans (Reg State.RBX) BX)|exact (eq_trans (Reg State.R12) Count)]]. }
 set(p1:=CoreWrites.resume p t ws) in *;set(v:=StateView.cpu t).
 destruct Sel as [Left RowsAt Kept Slot Rows Rest].
 assert (Same:forall g,g<>State.RAX -> g<>State.RCX -> g<>State.RSI -> g<>State.RDI -> g<>State.RBX -> g<>State.R12 ->
   State.reg t g=regs s (Correspond.gn g)) by (intros g;intros;rewrite Kept by assumption;apply Reg).
 (* What the stage block needs, on the two core states. *)
 assert (S:ChunkRows.selected e first n c t).
 { destruct Caller as [SP [R15 [R13 R14]]];constructor.
   - repeat split;rewrite Same by discriminate;assumption.
   - exact Left.
   - rewrite RowsAt;destruct (n<?8)%nat eqn:Short;[|apply Nat.ltb_ge in Short];
       (split;[unfold fits64 in *;lia|unfold IndexStores.allowed_inputs,disjoint in *;lia]).
   - exact Slot.
   - intros x X;apply Rest;fold f;lia.
   - intros j k J K;rewrite Rows,Byte by assumption.
     replace (ChunkRows.base e (ChunkRows.lane first n j)) with (base+40*Z.of_nat (Nat.min j (n-1)))
       by (unfold base,ChunkRows.base,ChunkRows.lane;rewrite Nat2Z.inj_add;ring).
     apply Outside,Borrowed;unfold base,ChunkRows.base in *;lia.
   - intros Full;rewrite RowsAt;now rewrite (proj2 (Nat.ltb_ge n 8) Full).
   - intros Short;rewrite RowsAt;now rewrite (proj2 (Nat.ltb_lt n 8) Short). }
 (* The stage block continues on the cursor that reads that state. *)
 pose proof Cur1 as [_ [W1 [Paid1 _]]].
 assert (PC1:ip p1=o+offset Stage).
 { change (State.rip t=o+82);rewrite End;apply Basics.w64_small.
   pose proof(Symbolic.decode_block_within _ _ _ _ Decode);unfold fits64 in Fit;lia. }
 destruct(StagedRows.transfer o text delta e first n c t (carry p1) Transfer P S
     (fun x X=>eq_trans (Byte x) (Saved x X)) (CallerSpills.keep_tables _ _ _ (fun x _=>Byte x) Tables))
   as [child [w [Body [Writes [ABI _ Bytes Indices Id Scratch Slots Table Next]]]]].
 destruct ABI as [Dest [Top [Ret [SI [CX [DI [Out Left']]]]]]].
 pose proof(Prologue.stack_writable _ _ Writes) as Conf.
 destruct(CursorSegment.advance o text 42 (conj Map Sep) Paid1 PC1 Body Conf) as [Run Done].
 assert (Checks:FetchAccess.checked perm (store_policy e) (writable e) o text 42 (State (Running 82) v (carry p1)))
   by (eapply StageSelection.staged;[exact P|exact Fit|exact Sep|exact Decode|exact S]).
 destruct(CursorProgram.checked_counted e (writable e) perm (store_policy e) o text 42 p1 82 child w
     Checks (conj Map Sep) PC1 Body Conf _ _ Cur1)
   as (u & Stage & Cur2).
 set(q:=LinkedRun.finish o p1 (child,w)) in *.
 exists u,q,(State.kmasks t);split;[exact (Permissions.run_append _ _ _ _ _ _ _ Select Stage)|].
 split;[exact Cur2|split].
 2:{ intros x X;change (mem(cpu_state child) x=mem s x).
     rewrite (steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ Body)).
     pose proof(out_stack _ P) as Apart.
     rewrite (WriteTrace.frame (Prologue.stack_region e) w Writes) by (unfold Prologue.stack_region,span,disjoint in *;lia).
     change (State.byte t x=mem s x);rewrite Rest by (unfold f,Rows.frame,sp,span,disjoint in *;lia);apply Byte. }
 constructor.
 - change (absolute o child=word(o+delta));unfold absolute;rewrite Dest;ring.
 - exact Done.
 - exact (segment_wf _ _ _ _ _ W1 Run).
 - exact Top.
 - exact Ret.
 - exact Bytes.
 - exact Indices.
 - exact (conj SI (conj CX (conj DI Id))).
 - exact (conj Scratch Out).
 - exact Left'.
 - intro More;change (regs(cpu_state child) 3%nat=ChunkRows.base e (first+8));rewrite (Next More);unfold ChunkRows.base;rewrite Nat2Z.inj_add.
   destruct Read as [[Lo Hi] _];unfold fits64,word64 in *;rewrite word_fits by (unfold word64;lia);ring.
 - split;[exact Slots|].
   apply Bool.andb_true_iff in BP as [B _];apply Bool.andb_true_iff in B as [Size Full];apply Z.ltb_lt in Size.
   unfold ChunkRows.Selection.bound,ChunkRows.Selection.listing in Choose.
   do 4 (let D:=fresh "ins" in apply Forall_cons_iff in Choose as [D Choose];cbv beta iota in D).
   pose proof(PreservedRegister.checks_next 5 text 56 _ _ _ 60 ltac:(lia) ins eq_refl ltac:(left;reflexivity) Full) as C.
   pose proof(PreservedRegister.checks_next 5 text 60 _ _ _ 66 ltac:(lia) ins0 eq_refl ltac:(left;reflexivity) C) as C0.
   pose proof(PreservedRegister.checks_next 5 text 66 _ _ _ 78 ltac:(lia) ins1 eq_refl ltac:(left;reflexivity) C0) as C1.
   pose proof(PreservedRegister.checks_next 5 text 78 _ _ _ 82 ltac:(lia) ins2 eq_refl ltac:(left;reflexivity) C1) as C2.
   change (regs(cpu_state child) 5%nat=regs e 5%nat).
   rewrite (PreservedRegister.run_keeps_at 5 o text Size _ _ v (carry p1) child _ C2 Body).
   change (State.reg t State.RBP=regs e 5%nat);rewrite Same by discriminate;exact OldBP.
 - exact Table.
Qed.
