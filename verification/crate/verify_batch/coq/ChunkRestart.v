From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds sym.cursors.WordSemantics
 sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.regions.MemoryGeometry sym.regions.FlatMemory.
From Ed25519Simd.VerifyBatch Require Import Image Return CallerSpills RejectExecution.
From Ed25519Simd.VerifyBatch Require ChunkRows ChunkStaging BatchWindow.
Local Open Scope Z_scope.

Definition code text delta := ChunkRows.Selection.bound text /\ TailWrites.bound text /\
 StageWrites.bound text delta /\ ChunkStaging.preserves_bp text=true /\ StageAccess.bound text delta.

(* The back edge leaves R13 at the original output capacity. Only R12 and
   the descriptor pointer advance when the next eight rows are staged. *)
Section Iteration.
Context `{iteration:BatchWindow.t}.
Theorem checked_frame pc dst o text delta e p values : matches pc dst text -> fits64 o (Z.of_nat(length text)) -> code text delta -> placement e -> ChunkRows.readable e ->
 mapped (mem e) o text -> (forall x,o<=x<o+Z.of_nat(length text) -> ~writable e x) ->
 post_with values o e (NextChunk p) ->
 exists q,ChunkStaging.guarded o text e (BatchWindow.first+8)%nat (BatchWindow.remaining e-8)%nat p q /\
   ChunkStaging.entry o delta e (BatchWindow.first+8) (BatchWindow.remaining e-8) q /\
 preserved (Return.span (output e) (Z.of_nat(Scatter.count e))) (mem(machine p)) (mem(machine q)).
Proof.
 intros Shape Fit [Select [Tail [Transfer [BP Decode]]]] P Read Map Sep
    [Paid [_ [_ [More [PC [SP [Remaining [_ [Saved [Bindings W]]]]]]]]]].
 destruct Saved as [Kept RBP];assert (Raw:CallerSpills.saved_caller e (machine p)) by (split;[apply (BatchWindow.raw_saved _ _ Kept)|exact RBP]).
 destruct Bindings as [Globals Cursor Tables].
 pose proof (BatchWindow.total e ltac:(lia)) as Total.
 apply (ChunkStaging.checked_frame pc dst o text delta e _ _ p Shape Fit Decode Select Tail Transfer BP);try assumption;try lia.
 - exact (conj SP Globals).
 - rewrite (Cursor More);unfold ChunkRows.base;rewrite Nat2Z.inj_add.
   destruct Read as [[L H] _];rewrite word_fits by (unfold word64 in *;lia);ring.
Qed.
End Iteration.
