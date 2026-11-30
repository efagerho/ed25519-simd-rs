From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.WordSemantics sym.regions.WordBounds sym.cursors.LinkedCalls sym.cursors.LinkedRun
 sym.cursors.ScalarBytes sym.cursors.ScalarWords sym.cursors.MappedFetch sym.regions.ByteMemory sym.regions.MemoryGeometry core.theory.WriteTrace.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar BatchDecode KeySquare.
From Ed25519Simd.VerifyBatch Require DecoderFrame DecoderFinish PairReturn KeyReturn FinishTrace ReturnedPoint
 DecoderEpilogue DecoderSpills SuspendedFrame RootDecision SignatureDecision.
Import ListNotations. Local Open Scope Z_scope.

Definition execute bias:=segment (base bias) text 10.
Record trace:=Trace { points:PairReturn.trace; returned:cursor }.
Definition observe pol bias e p bank:=bind (PairReturn.observe pol bias e p bank) (fun r=>
 option_map (Trace r) (execute bias (PairReturn.returned r))).
Definition result_masks t := FinishTrace.masks (PairReturn.signature (points t)).

(* Expose the two applications of the same finish and their live masks. *)
Lemma steps pol bias e d bank t : observe pol bias e d bank=Some t ->
 let pair:=points t in let key:=PairReturn.key pair in
 KeyReturn.observe pol bias e d bank=Some key /\
 FinishTrace.execute bias (KeyReturn.start key) (PowerWrites.return_masks(KeyReturn.power key))=Some(KeyReturn.finished key) /\
 SignatureFinish.enter bias (KeyReturn.returned key)=Some(PairReturn.sig_entry pair) /\
 FinishTrace.execute bias (PairReturn.sig_entry pair) (FinishTrace.masks(KeyReturn.finished key))=Some(PairReturn.signature pair) /\
 execute bias (PairReturn.returned pair)=Some(returned t).
Proof.
 unfold observe,PairReturn.observe;destruct (KeyReturn.observe _ _ _ _ _) as [k|] eqn:Key;[|discriminate];cbn [bind].
 destruct (SignatureFinish.enter _ _) as [v|] eqn:Enter;[|discriminate];cbn [bind].
 destruct (FinishTrace.execute _ v _) as [f|] eqn:Sig;[|discriminate];cbn [bind option_map].
 destruct (execute _ _) as [q|] eqn:Ret;intros [= <-];cbn [points returned PairReturn.key PairReturn.sig_entry PairReturn.signature].
 repeat split;try assumption. unfold KeyReturn.observe in Key.
 destruct (PowerWrites.observe _ _ _ _ _) as [r|];[|discriminate];cbn [bind] in Key.
 destruct (DecoderFinish.enter _ _) as [p|];[|discriminate];cbn [bind] in Key.
 destruct (FinishTrace.execute _ p _) eqn:Go;[|discriminate];injection Key as <-;exact Go.
Qed.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Record post pol bias e p t : Prop:=Post {
 decoded:PairReturn.post pol bias e (points t);
 resumes:ip(returned t)=bias+PrepareNative.common+142;
 writes:accounted e (writable e) (returned t);
 words:well_formed(machine(returned t));
 frame_top:regs(machine(returned t)) 4%nat=common_top pol e-104;
 restores:forall r,In r DecoderSpills.registers -> regs(machine(returned t)) r=regs(machine p) r;
 memory_after:mem(machine(returned t))=mem(machine(PairReturn.returned(points t)));
 caller_memory:preserved (DecoderSpills.caller_byte pol e) (mem(machine p)) (mem(machine(returned t)));
 mask_word:regs(machine(returned t)) 0%nat=
  256*regs(machine(PairReturn.returned(points t))) 0%nat+regs(machine(PairReturn.returned(points t))) 13%nat;
 key_bit:forall j,(j<8)%nat -> (Z.testbit (regs(machine(returned t)) 0%nat) (Z.of_nat j)=true <-> RootDecision.decodable e j);
 signature_bit:forall j,(j<8)%nat -> Z.testbit (regs(machine(returned t)) 0%nat) (8+Z.of_nat j)=true <->
  RootDecision.decodes true e j
}.

Theorem from_decoder pol bias e p bank : LoadedImage.environment pol bias e ->
 (bias+DecoderFrame.origin) mod 64=0 -> BatchDecode.entry pol bias e p -> well_formed(machine p) ->
 exists t,observe pol bias e p bank=Some t /\ post pol bias e p t.
Proof.
 intros Site Al E W;pose proof Site as [P I];destruct(PairReturn.from_decoder _ _ _ _ bank Site Al E W) as [r [R T]].
 pose proof(SuspendedFrame.after_both _ _ _ _ _ _ Site Al E W R T) as Saved.
 set (d:=PairReturn.returned r) in *;set (s:=machine d) in *;set (o:=base bias).
 pose proof(PairReturn.signature_result _ _ _ _ T) as Sig.
 pose proof(FinishTrace.coordinates _ _ _ _ _ _ Sig) as Coords.
 pose proof(ReturnedPoint.words _ _ _ _ _ _ Coords) as WD.
 pose proof(PairReturn.signature_mask _ _ _ _ T) as [S _];fold d s in S.
 assert (A:0<=regs s 13%nat<256) by (unfold s,d;rewrite (PairReturn.key_mask _ _ _ _ T);apply (FinishTrace.mask_byte _ _ _ _ _ _ (KeyReturn.finish_result _ _ _ _ (PairReturn.key_result _ _ _ _ T)))).
 destruct(DecoderEpilogue.masks o s (LinkedRun.carry d) S A) as [u [Pack [Mask [G M]]]].
 destruct(PairReturn.signature_entry _ _ _ _ T) as [_ [_ [_ [_ [_ [_ [_ [[_ [BP _]] _]]]]]]]].
 assert (U:regs u 5%nat=DecoderSpills.top pol e-8).
 { rewrite G by discriminate;unfold s,d,PairReturn.returned;rewrite (FinishTrace.callee_registers _ _ _ _ _ _ Sig) by discriminate;
   rewrite BP;unfold DecoderSpills.top;ring. }
 destruct(DecoderEpilogue.returns pol e o (machine p) u (Some false) P W U ltac:(rewrite M;exact (DecoderSpills.saved_part _ _ _ _ Saved))) as
   [last [Ret [PC [SP [Memory [EAX Regs]]]]]].
 pose proof(run_append _ 2 _ _ _ Pack 8 _ _ Ret) as All.
 pose proof(PairReturn.writes _ _ _ _ T) as Acc;fold d in Acc.
 destruct (CursorSegment.advance o text 10 (LoadedImage.symbol_available I (decode_in pol)) Acc (PairReturn.at_masks _ _ _ _ T) All (Forall_nil _)) as [End Paid].
 set (q:=LinkedRun.finish o d (last,[])) in *.
 assert (State:machine q=cpu_state last) by reflexivity.
 assert (F:word64(bias+PrepareNative.common+142)).
 { destruct(proj1(symbols _ _ _ _ I _ _ (in_common pol))) as [L H].
   assert (142<Z.of_nat(length CommonBytes.symbol_bytes)) by (vm_compute;reflexivity);unfold word64;lia. }
 assert (Result:regs(machine q) 0%nat=DecoderEpilogue.packed (regs s 13%nat) (regs s 0%nat)) by (now rewrite State,EAX,Mask).
 exists(Trace r q);split;[unfold observe;rewrite R;cbn [bind];unfold execute;fold o d;now rewrite End|].
 constructor;cbn [points returned].
 - exact T.
 - change (absolute o last=bias+PrepareNative.common+142);unfold absolute;rewrite PC.
   destruct E as [_ [_ [_ [_ [_ [_ [Caller _]]]]]]];unfold DecoderSpills.top;now rewrite Caller,(word_fits _ F),(word_fits _ F).
 - exact Paid.
 - eapply segment_wf;[exact WD|exact End].
 - rewrite State,SP;unfold DecoderSpills.top;ring.
 - now rewrite State.
 - rewrite State,Memory;exact M.
 - rewrite State,Memory,M;exact (DecoderSpills.caller_part _ _ _ _ Saved).
 - rewrite Result;apply DecoderEpilogue.packed_value;assumption.
 - intros j J;rewrite Result,(proj1(DecoderEpilogue.bits _ _ (Z.of_nat j) A ltac:(lia)));exact (PairReturn.key_accepts _ _ _ _ T j J).
 - intros j J;rewrite Result,(proj2(DecoderEpilogue.bits _ _ (Z.of_nat j) A ltac:(lia)));exact (SignatureDecision.bits _ _ _ _ P T j J).
Qed.
End Iteration.
