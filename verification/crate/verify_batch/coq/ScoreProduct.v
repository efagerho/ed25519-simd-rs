From Coq Require Import ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage.
From Ed25519Simd.VerifyBatch Require CandidateReturn.
Local Open Scope Z_scope.

Definition continuation pol bias:=bias+ScoreSetup.callee pol+match pol with Zip215=>51 end.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition from_candidate pol bias e candidate stop:=exists prev ladder product,
 LadderEntry.entry pol bias e prev ladder /\ LadderProduct.meaning pol bias e ladder product /\
 CandidateReturn.result e candidate stop /\ mem(machine stop)=mem(machine product).

Lemma zip_link bias pc e h r caller score : LoadedImage.loaded Zip215 bias (mem e) (writable e) ->
 ScoreStart.reached Zip215 bias pc e h r caller score ->
 read_word (mem(machine score)) (CandidateDigest.top e)=continuation Zip215 bias.
Proof.
 intros I Start;destruct Start as [_ [f [_ [_ [_ St]]]]];rewrite (ScoreStart.memory _ _ _ _ _ St).
   apply write_read_word;destruct(proj1(symbols _ _ _ _ I _ _ (ScoreSetup.image Zip215))) as [Lo Hi].
   assert (Size:51<Z.of_nat(length(ScoreSetup.code Zip215))) by (vm_compute;reflexivity);change (word64 (bias+ScoreSetup.callee Zip215+51));unfold word64;lia.
Qed.

End Iteration.
