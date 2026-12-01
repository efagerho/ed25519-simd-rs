From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.StoreHistory sym.regions.ByteMemory.
From Ed25519Simd.routes Require FramePointer.
From Curve25519.group Require Import Affine Representation SignedMultiple.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.FullLadder Require Call LoopFrame LoopReady.
From Machine Require sym.cursors.CursorRun.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require LadderLayout.
Local Open Scope Z_scope.

Definition region ladder:=FullLadder.Audit.footprint (machine ladder).
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Record meaning pol bias e ladder stop : Prop:=Meaning {
 next:ip stop=CandidateDigest.origin pol bias+LadderEntry.next pol;
 stack:regs(machine stop) 4%nat=CandidateDigest.dst e;
 saved:forall g,List.In g SysV.sysv_saved -> regs(machine stop) g=regs(machine ladder) g;
 words:well_formed(machine stop); history:StoreHistory.extends (region ladder) ladder stop;
 bound:strict(buffer_words (mem(machine stop)) (ScoreFrame.buffer e));
 value:forall j A,(j<8)%nat -> HashLayout.eligible pol e j ->
 PointEncoding.decodes (little_endian(key_bytes(HashLayout.row e j))) A ->
 represents_point (LadderEntry.full pol) (point_values (buffer_words (mem(machine stop)) (ScoreFrame.buffer e)) j)
   (verification_point (little_endian(s_bytes(HashLayout.row e j))) (Signature.challenge(HashLayout.row e j)) A)
}.

Theorem checked pol bias e prev ladder : LoadedImage.environment pol bias e -> Tables.mapped e bias ->
 FullLadder.Operands.valid_tables (machine ladder) generator (LadderTables.key e) ->
 LadderEntry.entry pol bias e prev ladder -> exists q,
 CursorRun.checked (FullLadder.Audit.permissions bias (machine ladder)) (Return.store_policy e) ladder q /\
 accounted e (writable e) q /\ meaning pol bias e ladder q.
Proof.
 intros Site Maps Tables L;pose proof (LoadedImage.site_image Site) as I.
 destruct (LadderLayout.checked _ _ _ _ _ Site Maps L) as [P V].
 pose proof (LadderEntry.writes _ _ _ _ _ L) as Paid.
 assert (Code:LoopReady.loaded bias (mem(machine ladder))).
 { intros a text Member;assert (Child:In (a,text) (children pol)).
   { apply LadderLayout.image,Member. }
   exact (proj1(mapped_now _ _ _ I _ _ _ Paid Child)). }
 destruct(LadderEntry.arguments _ _ _ _ _ L) as [SP [Pt [_ [_ [_ [_ Mode]]]]]].
 destruct (Call.returned _ _ P V Code (LadderEntry.at_ladder _ _ _ _ _ L) _ _ _ Tables Mode)
   as (q & Run & Hist & Back & Stack & Kept & WF & Bound & Value & _).
 assert (Loan:forall x,region ladder x -> writable e x).
 { intros x X;unfold region,FullLadder.Audit.footprint in X;rewrite Pt,SP in X.
   left;unfold span,CandidateDigest.dst,CandidateDigest.top,ScoreFrame.buffer,FramePointer.bottom in *.
   pose proof(Z.mod_pos_bound (ScoreFrame.top e-48) 64 ltac:(lia));unfold ScoreFrame.top,Rows.frame,sp in *;lia. }
 exists q;split.
 - intros ks c PC Rel;destruct (Run _ _ PC Rel) as (n & t & Steps & End).
   exists n,t;split;[|exact End];eapply Permissions.run_weaken with (small:=FullLadder.Audit.permissions bias (machine ladder));
     [|intros;assumption|intros;assumption|exact Steps].
   intros x H;apply Return.store_policy_spec,Loan;unfold FullLadder.Audit.store_policy,RegionABI.buffers_policy in H;
     cbn [State.writable] in H;now rewrite Bool.orb_true_iff,!RegionABI.between_spec in H.
 - split;[eapply StoreHistory.account;[exact Paid|eapply StoreHistory.lend;[exact Loan|exact Hist]]|constructor].
   + rewrite Back;unfold LoopFrame.top;rewrite SP;apply (LadderEntry.return_word _ _ _ _ _ L).
   + rewrite Stack;unfold LoopFrame.top;rewrite SP;ring.
   + exact Kept.
   + exact WF.
   + exact Hist.
   + rewrite <-Pt;exact Bound.
   + intros j A J On Key;pose proof(Value j J) as Q.
     unfold LoopReady.point in Q;rewrite Pt in Q;destruct(LadderLayout.signature_digits _ _ _ _ _ _ L J) as [_ S].
     rewrite (S (proj1 On)),(proj2(LadderEntry.challenge _ _ _ _ _ L j J) On) in Q.
     assert (K:LadderTables.key e j=A).
     { unfold LadderTables.key;destruct(LadderTables.choice (BatchDecode.original_encoding false e j)) as [D|[Bad _]].
       - exact (PointEncoding.decodes_unique _ _ _ D Key).
       - exfalso;exact (Bad A Key). }
     now rewrite K in Q.
Qed.
End Iteration.
