From Coq Require Import ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarWords sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar BatchDecode KeySquare DecoderSave SetupTail PairedSetup
 DecoderPower PowerWrites DecoderResume.
From Ed25519Simd.VerifyBatch Require DecoderFrame DecoderSpills SetupValues NativeWords RootTest DecoderFinish FinishProduct PairReturn KeyReturn FinishTrace ExtendedPoint RootAccept RootAdjusted RootSign ReturnedPoint SignatureFinish.
Local Open Scope Z_scope.

Lemma above pol e x : DecoderSpills.area pol e x -> link_slot pol e+648<=x /\ sp e-2048<=x<sp e.
Proof.
 unfold DecoderSpills.area,DecoderSpills.top,link_slot,DecoderFrame.top.
 pose proof(Z.mod_pos_bound (common_top pol e-112-40) 64 ltac:(lia)).
 unfold common_top,Rows.frame,sp in *;destruct pol;lia.
Qed.
Lemma away_stack pol e x : DecoderSpills.protected pol e x ->
 x<link_slot pol e-1936 \/ link_slot pol e+648<=x.
Proof.
 intros [A|[S _]];[right;exact(proj1(above _ _ _ A))|].
 unfold DecoderSpills.top,link_slot,DecoderFrame.top in *.
 pose proof(Z.mod_pos_bound (common_top pol e-112-40) 64 ltac:(lia)).
 unfold common_top,Rows.frame,sp in *;destruct pol;lia.
Qed.
Lemma off_point sig pol e x : placement e -> DecoderSpills.protected pol e x -> ~span (point e sig) 1280 x.
Proof. intros P [X|[_ F]];[|apply F];destruct(above _ _ _ X);destruct(scratch_stack _ P);
 unfold span,disjoint,point,point_offset in *;destruct sig;lia. Qed.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Lemma at_power pol bias e p bank t : LoadedImage.environment pol bias e ->
 (bias+DecoderFrame.origin) mod 64=0 -> BatchDecode.entry pol bias e p -> well_formed(machine p) ->
 DecoderPower.observe bias p bank=Some t -> DecoderSpills.retained pol e (machine p) (mem(machine(exponent_entry t))).
Proof.
 intros Site Al E W;pose proof Site as [P I];destruct(BatchDecode.from_decoder _ _ _ _ Site E) as [a [A SA]].
 pose proof(DecoderSpills.at_setup _ _ _ _ _ Site E A) as Saved.
 destruct(SetupTail.from_setup false _ _ _ a bank Site Al SA) as [k [B [SqK CK]]].
 pose proof(segment_wf _ _ _ p _ W A) as WA.
 destruct(SetupValues.setup_fields false _ _ _ P I _ _ _ Al SA WA B) as [_ AK].
 destruct(switch _ _ _ _ Site CK) as [b [C [SB More]]].
 pose proof(segment_wf _ _ _ _ _ (NativeWords.input_words_after _ _ _ _ WA B) C) as WB.
 destruct(SetupTail.from_setup true _ _ _ b (SetupTail.masks k) Site Al SB) as [r [D [SqR CR]]].
 destruct(SetupValues.setup_fields true _ _ _ P I _ _ _ Al SB WB D) as [_ AR].
 destruct(DecoderPower.from_setup _ _ _ _ Site CR) as [v [F [_ Enter]]].
 unfold DecoderPower.observe,observe_pair,SetupTail.observe;rewrite A;cbn [bind];rewrite B;cbn [bind];
 rewrite C;cbn [bind];rewrite D;cbn [bind option_map signature_r];rewrite F;intro Eq;injection Eq as <-.
 intros x X;change (mem(machine v) x=spill (regs(machine p)) (mem(machine p)) (DecoderSpills.top pol e) DecoderSpills.registers x);pose proof(away_stack _ _ _ X) as Away.
 rewrite Enter by (unfold span;lia).
 rewrite AR;[|split;[fold (link_slot pol e);lia|apply (off_point true pol e x P X)]].
 rewrite More by (unfold span;lia).
 rewrite AK;[exact (Saved x X)|split;[fold (link_slot pol e);lia|apply (off_point false pol e x P X)]].
Qed.

Theorem at_finish pol bias e p bank t : LoadedImage.environment pol bias e ->
 (bias+DecoderFrame.origin) mod 64=0 -> BatchDecode.entry pol bias e p -> well_formed(machine p) ->
 RootTest.observe pol bias e p bank=Some t -> RootTest.post pol bias e t ->
 DecoderSpills.retained pol e (machine p) (mem(machine(RootTest.finish_entry t))).
Proof.
 intros Site Al E W Run T;pose proof (LoadedImage.site_placement Site) as P;unfold RootTest.observe,PowerWrites.observe in Run.
 destruct(DecoderPower.observe bias p bank) as [inputs|] eqn:A;[|discriminate];cbn [bind] in Run.
 destruct(PowerWrites.execute _ _ _ _) as [back|] eqn:B;[|discriminate];cbn [option_map bind after_power] in Run.
 destruct(DecoderFinish.enter _ _) as [begin|] eqn:C;[|discriminate];cbn [bind] in Run.
 destruct(FinishProduct.finish bias begin);[|discriminate];injection Run as <-.
 destruct(RootTest.power_result _ _ _ _ T) as [D [R _]].
 destruct(DecoderResume.after_return _ _ _ _ _ P (proj1(proj2 D)) (NativeWords.pow2_entry_words _ _ _ _ W A) R) as [Ready F].
 destruct(DecoderFinish.from_power _ _ _ _ Site Ready) as [q [C' [_ [G _]]]];change (DecoderFinish.enter bias (RegionCursor.resumed back)=Some q) in C';rewrite C in C';injection C' as <-.
 pose proof(at_power _ _ _ _ _ _ Site Al E W A) as Saved.
 intros x X;change (mem(machine begin) x=spill (regs(machine p)) (mem(machine p)) (DecoderSpills.top pol e) DecoderSpills.registers x);pose proof(away_stack _ _ _ X) as Away.
 rewrite G by (unfold span;lia);rewrite F;[exact (Saved x X)|].
 change (~(link_slot pol e+8<=x<link_slot pol e+8+640 \/
   link_slot pol e-1928+1928-1936<=x<link_slot pol e-1928+1928-8));lia.
Qed.

Lemma observed_test pol bias e p bank t : PairReturn.observe pol bias e p bank=Some t ->
 RootTest.observe pol bias e p bank=Some(KeyReturn.comparison(PairReturn.key t)).
Proof.
 unfold PairReturn.observe;destruct (KeyReturn.observe _ _ _ _ _) as [key|] eqn:K;[|discriminate];cbn [bind].
 destruct (SignatureFinish.enter _ _) as [sig|];[|discriminate];cbn [bind].
 destruct (FinishTrace.execute _ _ _);intros [= <-];exact (KeyReturn.observed_test _ _ _ _ _ _ K).
Qed.

Theorem after_both pol bias e p bank t : LoadedImage.environment pol bias e ->
 (bias+DecoderFrame.origin) mod 64=0 -> BatchDecode.entry pol bias e p -> well_formed(machine p) ->
 PairReturn.observe pol bias e p bank=Some t -> PairReturn.post pol bias e t ->
 DecoderSpills.retained pol e (machine p) (mem(machine(PairReturn.returned t))).
Proof.
 intros Site Al E W Run T;pose proof (LoadedImage.site_placement Site) as P;pose proof(PairReturn.key_result _ _ _ _ T) as Key.
 pose proof(KeyReturn.test_result _ _ _ _ Key) as Test.
 pose proof(at_finish _ _ _ _ _ _ Site Al E W (observed_test _ _ _ _ _ _ Run) Test) as Saved.
 intros x X;pose proof(away_stack _ _ _ X) as Away.
 assert (Protected:forall sig,ExtendedPoint.protected sig pol e x).
 { intro sig;pose proof(off_point sig pol e x P X);unfold ExtendedPoint.protected,span in *;lia. }
 unfold PairReturn.returned.
 rewrite (FinishTrace.frame _ _ _ _ _ _ (PairReturn.signature_result _ _ _ _ T) x (Protected true)),
   (PairReturn.call_memory _ _ _ _ T x ltac:(unfold span;lia)).
 unfold KeyReturn.returned;rewrite (FinishTrace.frame _ _ _ _ _ _ (KeyReturn.finish_result _ _ _ _ Key) x (Protected false)).
 exact (Saved x X).
Qed.
End Iteration.
