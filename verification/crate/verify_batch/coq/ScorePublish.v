From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarWords sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.MappedFetch sym.regions.ByteMemory sym.regions.FlatMemory core.theory.WriteTrace sym.regions.MemoryGeometry sym.regions.RegionResult.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require ScoreContinue DispatchBounds.
Local Open Scope Z_scope.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition stored e p mask (m:ByteRanges.bytes):=forall j,(j<Nat.min (BatchWindow.remaining e) 8)%nat ->
 m(output e+Z.of_nat(Scatter.position e (BatchWindow.first+j)))=ScatterValues.verdict
   (fun i=>mem(machine p)(Rows.frame e+856+Z.of_nat i)) mask j.

Lemma returned_values mask pol bias pc e t p : LoadedImage.environment pol bias e ->
 (0<BatchWindow.remaining e)%nat -> Scatter.indices e -> ScoreTail.entry bias pc e t p mask ->
 exists q,Scattered.execute bias p=Some q /\ Scattered.result e p q (bias+pc+539) /\
 preserved (BatchWindow.protected e) (mem(machine p)) (mem(machine q)) /\
 regs(machine q) 0%nat=1 /\ stored e p mask (mem(machine q)).
Proof.
 intros Site Live Idx Tail;pose proof Site as [P I].
 destruct(ScoreTail.args _ _ _ _ _ _ Tail) as [AX [DI [SI DX]]].
 assert (N:regs(machine p) 2%nat=Z.of_nat(Scatter.count e)).
 { rewrite DX;unfold Scatter.count;rewrite Z2Nat.id by apply (initial_cpu _ P);reflexivity. }
 pose proof(ScoreTail.target _ _ _ _ _ _ Tail) as PC;pose proof(ScoreTail.writes _ _ _ _ _ _ Tail) as Paid.
 destruct(Scattered.checked pol bias e p _ Site Paid PC (ScoreTail.sp _ _ _ _ _ _ Tail)
    (ScoreTail.ret _ _ _ _ _ _ Tail) SI N (proj2(proj2(ScoreTail.words _ _ _ _ _ _ Tail)))) as [q [Run End]].
 destruct(mapped_now _ _ _ I _ _ _ Paid (LoadedImage.scatter pol)) as [Child Apart].
 assert (SepOut:forall x,bias+Zip215.ScatterBytes.address<=x<bias+Zip215.ScatterBytes.address+Z.of_nat(length Zip215.ScatterBytes.symbol_bytes) ->
    ~(output e<=x<output e+Z.of_nat(Scatter.count e))) by (intros x X Y;apply (Apart x X);right;right;exact Y).
 destruct(RejectOutputs.published_values mask _ e p q P Live Idx PC DI SI N AX (ScoreTail.metadata _ _ _ _ _ _ Tail)
   Child SepOut Run) as [ScatterFrame O].
 exists q;exact (conj Run (conj End (conj ScatterFrame O))).
Qed.

Lemma publish_values mask pol bias pc dst text e t p : Image.matches pc dst text -> DispatchBounds.bound pc text ->
 LoadedImage.environment pol bias e -> fits64 (bias+pc) (Z.of_nat(length text)) ->
 mapped (mem e) (bias+pc) text -> (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x) ->
 (0<BatchWindow.remaining e)%nat -> Scatter.indices e -> ScoreTail.entry bias pc e t p mask ->
 exists back edge,Scattered.execute bias p=Some back /\ Scattered.result e p back (bias+pc+539) /\
 ScoreContinue.execute (bias+pc) text back=Some edge /\ RejectExecution.post_with (stored e p mask) (bias+pc) e edge.
Proof.
 intros Code [_ [_ [Exit Len]]] Site Range Map Sep Live Idx Tail;pose proof Site as [P I].
 destruct (returned_values _ _ _ _ _ _ _ Site Live Idx Tail) as (q & Run & End & ScatterFrame & O).
 assert (Back:ip q=bias+pc+539).
 { rewrite (Scattered.target _ _ _ _ End);apply word_fits;change (574<Z.of_nat(length text)) in Len;unfold fits64,word64 in *;lia. }
 assert (Left:regs(machine q) 12%nat=BatchWindow.next_count e).
 { rewrite (Scattered.saved _ _ _ _ End) by (simpl;tauto);exact (ScoreTail.left _ _ _ _ _ _ Tail). }
 destruct(ScoreTail.saved _ _ _ _ _ _ Tail) as [Spills BP].
 assert (Saved:BatchWindow.saved_caller e (machine q)).
 { split.
   - intros x X;rewrite (ScatterFrame x X);apply Spills,X.
   - rewrite (Scattered.saved _ _ _ _ End) by (simpl;tauto);exact BP. }
 assert (Bindings:ChunkContext.bindings e (machine q)).
 { apply (ChunkContext.preserve e (machine p) (machine q) (ScoreTail.restart _ _ _ _ _ _ Tail) (Scattered.saved _ _ _ _ End)).
   intros x X;apply (Scattered.outside _ _ _ _ End);destruct(out_stack _ P);unfold Scattered.region,Rows.frame,sp,ByteRanges.disjoint in *;lia. }
 destruct(ScoreContinue.checked_with (stored e p mask) _ _ _ _ _ _ Code Exit P Map Sep Back (Scattered.stack _ _ _ _ End)
   (Scattered.writes _ _ _ _ End) Left Saved Bindings O (ScalarWords.returning_wf _ _ _ _ _ (ScoreTail.words _ _ _ _ _ _ Tail) Run)) as [r [Next Post]].
 exists q,r;exact (conj Run (conj End (conj Next Post))).
Qed.
End Iteration.
