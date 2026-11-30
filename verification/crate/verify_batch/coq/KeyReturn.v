(* The key and R finish on the same instructions with different input rows. *)
From Coq Require Import List ZArith.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.RegionCursor.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchDecode KeySquare.
From Ed25519Simd.VerifyBatch Require DecoderFrame PowerWrites DecoderFinish RootTest RootDecision FinishTrace.
Local Open Scope Z_scope.

Record trace:=Trace { power:PowerWrites.checkpoints; start:cursor; finished:FinishTrace.trace }.
Definition returned t:=FinishTrace.returned(finished t).
Definition comparison t:=RootTest.Trace (power t) (start t) (FinishTrace.test(finished t)).
Definition observe pol bias e p bank:=bind (PowerWrites.observe pol bias e p bank) (fun r=>
 bind (DecoderFinish.enter bias (resumed(PowerWrites.after_power r))) (fun key=>
 option_map (Trace r key) (FinishTrace.execute bias key (PowerWrites.return_masks r)))).

Lemma observed_test pol bias e p bank t : observe pol bias e p bank=Some t ->
 RootTest.observe pol bias e p bank=Some(comparison t).
Proof.
 unfold observe,RootTest.observe;destruct (PowerWrites.observe _ _ _ _ _) as [r|];[|discriminate];cbn [bind].
 destruct (DecoderFinish.enter _ _) as [key|];[|discriminate];cbn [bind].
 destruct (FinishTrace.execute _ _ _) as [f|] eqn:Done;intros [= <-].
 now rewrite (proj1(FinishTrace.steps _ _ _ _ Done)).
Qed.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context {iteration:BatchWindow.t}.
Record post pol bias e t:Prop:=Post {
 test_result:RootTest.post pol bias e (comparison t);
 finish_result:FinishTrace.post false pol bias e (start t) (finished t)
}.

Lemma accepts pol bias e t : post pol bias e t -> forall j,(j<8)%nat ->
 (Z.testbit (regs(machine(returned t)) 0%nat) (Z.of_nat j)=true <-> RootDecision.decodable e j).
Proof.
 intros [T F] j J;unfold returned;rewrite (proj1(FinishTrace.mask_bit _ _ _ _ _ _ F j J));exact (RootDecision.bits _ _ _ _ T j J).
Qed.

Theorem from_decoder pol bias e p bank : LoadedImage.environment pol bias e ->
 (bias+DecoderFrame.origin) mod 64=0 -> BatchDecode.entry pol bias e p -> well_formed(machine p) ->
 exists t,observe pol bias e p bank=Some t /\ post pol bias e t.
Proof.
 intros Site Al Entry W;destruct(RootTest.from_decoder _ _ _ _ bank Site Al Entry W) as ([r key cmp] & Seen & T).
 destruct (RootTest.observed_steps _ _ _ _ _ _ Seen) as [Power [Enter Test]].
 destruct (FinishTrace.checked false _ _ _ key (PowerWrites.return_masks r) Site (RootTest.finish_arguments _ _ _ _ T)) as (f & Go & F).
 cbn [RootTest.power RootTest.finish_entry RootTest.at_test] in Power,Enter,Test.
 rewrite (proj1(FinishTrace.steps _ _ _ _ Go)) in Test;injection Test as <-.
 exists (Trace r key f);split;[unfold observe;rewrite Power;cbn [bind];rewrite Enter;cbn [bind];now rewrite Go|constructor;assumption].
Qed.
End Iteration.
