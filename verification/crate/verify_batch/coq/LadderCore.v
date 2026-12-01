(* Apply the ladder ABI to the challenge and signed tables of this batch. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory.
From Machine.core Require Bits State Step.
From Machine.core.theory Require BlockWalk Permissions.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require LinkedCore CandidateCore TableCertificate ScoreProduct.
Local Open Scope Z_scope.
Module F:=FullLadder.Audit.
Module O:=FullLadder.Operands.

Section Ladder.
Context {window:BatchWindow.t}.
Variables (pol:Equations.policy) (bias:Z) (e:cpu).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation policy:=(Return.store_policy e).

Lemma product prev ladder bank s : VerifyBatch.Tables.mapped e bias ->
 O.valid_tables (machine ladder) Equations.generator (LadderTables.key e) ->
 LadderEntry.entry pol bias e prev ladder -> cursor_at e ladder bank s ->
 exists n v stop,Machine.core.Access.run (CandidateAccess.permissions pol bias e) policy n s=Some v /\ cursor_at e stop bank v /\
   LadderProduct.meaning pol bias e ladder stop.
Proof.
 intros Maps Tables Entry Cur.
 destruct (LadderProduct.checked _ _ _ _ _ site Maps Tables Entry) as (q & Body & Paid & Value).
 destruct (Body _ _ (proj1 Cur) (proj2(proj2(proj2 Cur)))) as (n & t & Run & IP & End).
 exists n,t,q;split.
 { eapply Permissions.run_weaken_permissions;[apply CandidateAccess.product_fetch|
    apply (CandidateAccess.product_read _ _ _ _ _ Entry)|exact Run]. }
 split;[|exact Value].
 exact (conj IP (conj (LadderProduct.words _ _ _ _ _ Value) (conj Paid End))).
Qed.

End Ladder.

Theorem returned {window:BatchWindow.t} pol bias pc text e p bank s :
 admissible pol bias pc text e -> (0<BatchWindow.remaining e)%nat ->
 CandidateEntry.entry pol bias e p -> cursor_at e p bank s ->
 exists n t q ks,Machine.core.Access.run (CandidateAccess.permissions pol bias e) (Return.store_policy e) n s=Some t /\ cursor_at e q ks t /\
 ip q=read_word (mem(machine p)) (CandidateDigest.top e) /\ ScoreProduct.from_candidate pol bias e p q.
Proof.
 intros Adm N E Cur;pose proof (BatchWindow.total e N) as Total.
 assert (Live:(0<Scatter.count e)%nat) by lia.
 destruct (batch_inputs _ _ _ _ _ Adm Live) as [P [_ [_ [Maps _]]]].
 pose proof (callee_image _ _ _ _ _ Adm Live) as Img;pose (site:=LoadedImage.Environment P Img).
 destruct (CandidateCore.ladder _ _ _ site _ _ _ E Cur) as (n & t & ladder & prev & ks & Run & At & Entry & digest & D & Ret).
 destruct (product _ _ _ site _ _ _ _ Maps
   (LadderTables.supplied _ _ _ _ _ Img Maps (Tables.loaded _ _ TableCertificate.static_tables_correct Maps) Entry)
   Entry At) as (k & v & stop & Body & End & Value).
 destruct (CandidateReturn.checked _ _ _ _ _ _ _ _ site E D Ret Entry Value (proj1(proj2(proj2 End)))) as (q & Go & Post & Mem).
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (ScoreStart.candidate_image pol) End (CandidateReturn.log_ok _ _ _ Post) Go)
   as (u & Back & Final).
 exists (n+(k+4))%nat,u,q,ks;split.
 { eapply Permissions.run_append;[exact Run|eapply Permissions.run_append;[exact Body|]].
   eapply (CandidateAccess.guard _ _ _ site _ _ _ _ _ _ _ (CandidateAccess.unwind _ _ _ P) End);
     [exact (LadderProduct.next _ _ _ _ _ Value)| |exact Back].
   rewrite (Related.rd_reg _ _ _ _ (LadderProduct.words _ _ _ _ _ Value) (proj2(proj2(proj2 End)))).
   exact (LadderProduct.stack _ _ _ _ _ Value). }
 split;[exact Final|split].
 - exact (CandidateReturn.back _ _ _ Post).
 - exists prev,ladder,stop;auto.
Qed.
