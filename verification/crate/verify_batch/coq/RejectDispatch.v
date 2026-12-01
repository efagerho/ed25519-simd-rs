From Machine Require sym.cursors.CursorSegment.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
From Machine Require sym.cursors.CursorProgram.
From Machine.core.theory Require Permissions.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.InstructionRoute sym.cursors.LinkedRun sym.cursors.ScalarByteMemory sym.cursors.PreservedRegister
 sym.regions.ByteMemory sym.regions.FlatMemory core.theory.WriteTrace sym.regions.MemoryGeometry.
From Ed25519Simd.Zip215 Require ScatterBytes ScatterTrace ScatterReturn.
From Ed25519Simd.VerifyBatch Require Import Policy Image Rows Return LoadedImage Prologue BatchScalar PrepareUnwind.
From Ed25519Simd.VerifyBatch Require RejectOutputs Scattered ScatterAccess RejectArgumentAccess.
From Ed25519Simd.VerifyBatch Require ChunkContext.
From Machine Require Import sym.regions.RegionResult.
Import ListNotations. Local Open Scope Z_scope.

Definition scatter := Zip215.ScatterBytes.address.
Definition path pc : list line :=
 (ltac:(InstructionRoute.decoded_path Image.local_code ([(385,2);(541,5)]%nat)) : list line) ++
 [(569,5%nat,Instr.CALL (scatter-(pc+574)))].
Definition bound pc text := linked text (path pc) /\ RejectArgumentAccess.bound pc text.
Definition pending top x := top-8<=x<top \/ top+856<=x<top+864.

Lemma dispatch bias pc text s c top : bound pc text -> regs s 0%nat mod 2^32=0 -> regs s 4%nat=top ->
 8<=top -> top+864<2^64 -> word64(bias+scatter) ->
 exists last ws,run 8 (ScalarBytes.fetch (bias+pc) text) (State (Running 385) s c)=Some(last,ws) /\
 loc last=Running (scatter-pc) /\ regs(cpu_state last) 4%nat=top-8 /\
 regs(cpu_state last) 6%nat=regs s 14%nat /\ regs(cpu_state last) 2%nat=regs s 13%nat /\
 read_word (mem(cpu_state last)) (top-8)=word(bias+pc+574) /\
 regs(cpu_state last) 12%nat=regs s 12%nat /\ confined (pending top) ws /\
 regs(cpu_state last) 7%nat=top+856 /\ regs(cpu_state last) 0%nat=0 /\ regs(cpu_state last) 5%nat=regs s 5%nat /\
 forall g,In g sysv_saved -> regs(cpu_state last) g=regs s g.
Proof.
 intros [Bound _] Zero SP Lo Hi Dest;do 2 eexists;split.
 - apply (checked _ _ _ Bound);cbn [path app follow loc cpu_state cf step option_map eval_condition with_zf flag];
     rewrite Zero;reflexivity.
 - cbn [path app follow loc cpu_state cf step option_map eval_condition with_zf flag];rewrite ?Zero.
   cbn [loc cpu_state regs mem with_zf with_words set set_regs effective push push_words put Nat.eqb app].
   rewrite SP. repeat match goal with |-context[word ?a]=>rewrite (word_fits a ltac:(unfold word64 in *;lia)) end.
   split;[f_equal;replace (bias+pc+(569+Z.of_nat 5+(scatter-(pc+574)))) with (bias+scatter) by ring;
       rewrite ?(word_fits _ Dest);ring|].
   split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split.
   + apply read_word_encoded;intros k K;unfold store_word;rewrite write_at by lia;reflexivity.
   + split;[reflexivity|]. split;[|split;[f_equal;ring|split;[reflexivity|split;[reflexivity|intros g [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity]]]]. apply Forall_cons;[|apply Forall_cons;[|apply Forall_nil]].
     * intros x X;right;change (top+0+856<=x<top+0+856+8) in X;lia.
     * intros x X;left;change (top-8<=x<top-8+8) in X;lia.
Qed.

Definition scatter_stores bias pc text p :=
 bind (LinkedRun.segment (bias+pc) text 8 p)
      (returning (bias+scatter) (length Zip215.ScatterBytes.symbol_bytes) 88).
Definition permissions bias pc text e := Permissions.join (RejectArgumentAccess.permissions (bias+pc) text)
 (ScatterAccess.permissions (bias+scatter) (Rows.frame e+856) (Rows.frame e-8)).
Definition guarded bias pc text e p q := forall dst ks c,Image.matches pc dst text ->
 CursorProgram.at_cursor e (writable e) p ks c -> exists n u,
 Machine.core.Access.run (permissions bias pc text e) (store_policy e) n c=Some u /\
 CursorProgram.at_cursor e (writable e) q ks u.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition continued bias pc e q := ip q=bias+pc+offset Continue /\
 regs(machine q) 4%nat=Rows.frame e /\ accounted e (writable e) q /\ regs(machine q) 12%nat=BatchWindow.next_count e.

Theorem resume pol bias pc text e p :
 bound pc text -> LoadedImage.environment pol bias e ->
 fits64 (bias+pc) (Z.of_nat(length text)) -> offset Continue<Z.of_nat(length text) ->
 mapped (mem e) (bias+pc) text ->
 (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text)->~writable e x) ->
 accounted e (writable e) p -> ip p=word(bias+pc+offset Prepared) ->
 regs(machine p) 4%nat=Rows.frame e -> Prologue.output_registers e (machine p) ->
 regs(machine p) 12%nat=BatchWindow.next_count e -> regs(machine p) 0%nat mod 2^32=0 ->
 (0<BatchWindow.remaining e)%nat -> Scatter.indices e -> BatchWindow.metadata e (mem(machine p)) -> BatchWindow.saved_caller e (machine p) -> byte_memory(mem(machine p)) ->
 ChunkContext.bindings e (machine p) ->
 exists q,scatter_stores bias pc text p=Some q /\ guarded bias pc text e p q /\ continued bias pc e q /\ RejectOutputs.outputs e (machine q) /\ BatchWindow.saved_caller e (machine q) /\ byte_memory(mem(machine q)) /\ ChunkContext.bindings e (machine q).
Proof.
 intros Code Site Range Length Bytes Apart Prev IP SP [Count Out] Left Zero Live Indices Meta [Spills BP] Octets Bindings;pose proof Site as [Place Image].
 change 574 with (offset Continue) in *.
 assert (R:word64(bias+pc+574) /\ word64(bias+pc+385)) by
   (change (574<Z.of_nat(length text)) in Length;unfold fits64,word64 in *;lia).
 destruct (stack_ok _ Place) as [[Lo Hi] _].
 destruct (dispatch bias pc text (machine p) (carry p) (Rows.frame e) Code Zero SP
  ltac:(unfold Rows.frame,sp in *;lia) ltac:(unfold Rows.frame,sp in *;lia)
  (mapped_word _ _ _ Image _ _ (LoadedImage.scatter _) ltac:(vm_compute;reflexivity)))
   as [s [w [Step [Target [Stack [D [N [Back [CarryLeft [Safe [MetaPtr [Cleared [BP0 GPR]]]]]]]]]]]]].
 assert (W:confined (writable e) w) by (eapply Forall_impl;[|exact Safe];intros z K x X;left;
     specialize(K x X);unfold pending,Rows.frame,sp,span in *;lia).
 change (ip p=word(bias+pc+385)) in IP;rewrite (word_fits _ (proj2 R)) in IP.
 destruct (CursorSegment.advance _ _ _ (conj Bytes Apart) Prev IP Step W) as [Dispatch Paid].
 set (s0:=LinkedRun.finish (bias+pc) p (s,w)) in *.
 assert (At:ip s0=bias+scatter) by (unfold s0;cbn [LinkedRun.finish ip];unfold absolute;rewrite Target;ring).
 destruct(mapped_now _ _ _ Image _ _ _ Paid (LoadedImage.scatter _)) as [Map Separate].
 set (len:=Z.of_nat(Scatter.count e)).
 assert (Len:regs e 6%nat=len).
 { unfold len,Scatter.count;rewrite Z2Nat.id by (pose proof (proj1(initial_cpu _ Place) 6%nat);unfold word64 in *;lia);
   reflexivity. }
 assert (Const:forall x,bias+scatter<=x<bias+scatter+Z.of_nat(length Zip215.ScatterBytes.symbol_bytes)->
     ~Zip215.ScatterTrace.output (output e) len x).
 { intros x X H;apply (Separate x X);right;right;exact H. }
 assert (RegD:regs(machine s0) 6%nat=output e) by exact (eq_trans D Out).
 assert (RegN:regs(machine s0) 2%nat=len) by exact (eq_trans N (eq_trans Count Len)).
 assert (B:byte_memory(mem(machine s0))).
 { apply (ScalarByteMemory.run_bytes 8 (bias+pc) (length text) (State(Running 385)(machine p)(carry p)) s w);
   [exact Octets|exact (run_lift _ _ _ _ _ _ _ Step W (image_after _ _ _ _ _ Prev Bytes Apart) Apart)]. }
 destruct(Scattered.checked pol bias e s0 _ Site Paid At Stack Back RegD RegN B) as [q [Returned End]].
 assert (MetaChild:BatchWindow.metadata e (mem(machine s0))).
 { eapply IndexStores.metadata_preserved;[|exact Meta];intros x X;change (mem(cpu_state s) x=mem(machine p) x).
   rewrite (steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ Step));apply (WriteTrace.frame _ _ Safe);unfold pending;lia. }
 destruct(RejectOutputs.published (bias+scatter) e s0 q Place Live Indices At MetaPtr RegD RegN Cleared MetaChild Map Const Returned)
   as [ScatterFrame Result].
 exists q;split;[unfold scatter_stores;rewrite Dispatch;exact Returned|split].
 { intros dst ks c Shape Cur.
   pose proof (RejectArgumentAccess.dispatch _ _ _ _ _ _ (carry p) Shape (proj2 Code) Range Apart Zero) as Check.
   destruct (CursorProgram.checked_counted _ _ _ _ _ _ _ _ _ _ _ Check (conj Bytes Apart) IP Step W ks c Cur)
     as (u & Head & AtChild).
   destruct (ScatterAccess.returned _ _ _ _ _ _ _ Site AtChild (Scattered.writes _ _ _ _ End)
     At MetaPtr Stack Returned) as (k & v & _ & Tail & EndAt).
   exists (8+k)%nat,v;split;[exact (Permissions.run_join _ _ _ _ _ _ _ _ Head Tail)|exact EndAt]. }
 split.
 - unfold continued;rewrite (Scattered.target _ _ _ _ End),ScalarRefinement.word_idempotent,(word_fits _ (proj1 R)).
   split;[reflexivity|split;[exact (Scattered.stack _ _ _ _ End)|split;[exact (Scattered.writes _ _ _ _ End)|]]].
   rewrite (Scattered.saved _ _ _ _ End 12%nat) by (simpl;tauto);exact (eq_trans CarryLeft Left).
 - split.
   + exact Result.
   + split;[split|split;[exact (Scattered.bytes _ _ _ _ End)|]].
     3:{ apply (ChunkContext.preserve e (machine p) (machine q) Bindings).
         - intros g G;rewrite (Scattered.saved _ _ _ _ End g G);exact(GPR g G).
         - intros x X;rewrite (Scattered.outside _ _ _ _ End) by (destruct(out_stack _ Place);unfold Scattered.region,Rows.frame,sp,disjoint in *;lia).
           change (mem(cpu_state s) x=mem(machine p) x);rewrite (steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ Step));
             apply (WriteTrace.frame _ _ Safe);unfold pending;lia. }
     * intros x X;rewrite (ScatterFrame x X).
       change (mem(cpu_state s) x=BatchWindow.expected e x).
       pose proof(BatchWindow.geometry _ _ X) as G.
       rewrite (steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ Step)),(WriteTrace.frame _ _ Safe)
         by (unfold pending,BatchWindow.external_byte,Rows.frame,sp in *;lia);apply Spills,X.
     * rewrite (Scattered.saved _ _ _ _ End 5%nat) by (simpl;tauto);exact (eq_trans BP0 BP).
Qed.
End Iteration.
