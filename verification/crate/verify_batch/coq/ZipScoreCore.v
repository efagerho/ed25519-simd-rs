(* Follow the ZIP candidate return, the torsion check and the scatter RET
   without changing the incoming flags, registers, bytes or opmask bank. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.RegionResult.
From Machine.core Require State Step.
From Machine.core.theory Require Permissions.
From Machine Require sym.cursors.Related sym.cursors.CursorProgram.
From Ed25519Simd.VerifyBatch Require Import Policy Audit.
From Ed25519Simd.VerifyBatch Require LinkedCore LadderCore ScorePublishCore ScoreAccess.
Local Open Scope Z_scope.

Section Score.
Context {window:BatchWindow.t}.
Variables (bias pc:Z) (text:list Z) (e:cpu).
Hypotheses (adm:admissible Zip215 bias pc text e)
 (site:LoadedImage.environment Zip215 bias e).
Local Notation policy:=(Return.store_policy e).
Local Notation allowed:=(Return.writable e).

Theorem scoring h r caller score ks s : (0<BatchWindow.remaining e)%nat ->
 ScoreStart.reached Zip215 bias pc e h r caller score -> cursor_at e score ks s ->
 ScatterCall.by_run (Machine.core.Access.run (ScoreAccess.permissions bias e) policy) Zip215 bias pc e s.
Proof.
 intros N Ready At;pose proof (LoadedImage.site_placement site) as P.
 pose proof (CandidateEntry.zip _ _ _ _ _ _ _ P Ready) as E.
 destruct (LadderCore.returned _ _ _ _ _ _ _ _ adm N E At) as (i & a & q & bank & Ladder & Ret & PC & Value).
 apply ScoreAccess.candidate in Ladder.
 rewrite (ScoreProduct.zip_link _ _ _ _ _ _ _ (LoadedImage.site_image site) Ready) in PC.
 pose proof (ZipResume.checked _ _ _ _ _ _ _ _ P Ready PC E Value) as Resume.
 destruct (ZipTorsionCall.checked _ _ _ _ _ site Resume) as (child & Go & Call).
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (ScoreSetup.image Zip215) Ret (ZipTorsionCall.writes _ _ _ _ _ Call) Go)
   as (b & Send & Into).
 destruct (ZipTorsion.checked _ _ _ _ _ _ _ site Call Into) as (k & c & back & Test & After & Result).
 apply (ScoreAccess.torsion _ _ _ _ _ _ _ Call Into) in Test.
 destruct (ZipVerdict.checked _ _ _ _ _ site Result) as (scat & Finish & V).
 destruct (ScoredChunk.zip _ _ _ _ V) as (prior & mask & Tail & Bits).
 unfold ZipVerdict.execute in Finish;destruct (ZipVerdict.intersect bias back) as [mid|] eqn:Mask;[|discriminate].
 destruct (LinkedCore.segments _ _ _ site _ _ 4 8 _ _ _ _ _ (ScoreSetup.image Zip215) After
   (ScoreTail.writes _ _ _ _ _ _ Tail) Mask Finish) as (d & Unwind & Scatter).
 exists (i+(3+(k+12)))%nat,d,scat,(State.kmasks c),prior,mask;split.
 - eapply Permissions.run_append;[exact Ladder|];eapply Permissions.run_append.
   + eapply (ScoreAccess.guard _ _ _ _ _ _ _ _ _ site (ScoreAccess.send _ _) Ret);
       [exact (ZipResume.at_return _ _ _ _ _ Resume)|exact I|exact Send].
   + eapply Permissions.run_append;[exact Test|].
     eapply (ScoreAccess.guard _ _ _ _ _ _ _ _ _ site (ScoreAccess.finish _ _ P) After);
       [exact (ZipTorsion.back _ _ _ _ _ Result)| |exact Unwind].
     rewrite (Related.rd_reg _ _ _ _ (ZipTorsion.words _ _ _ _ _ Result) (proj2(proj2(proj2 After)))).
     exact (ScoreSaved.fp _ _ _ _ _ (ZipTorsion.frame _ _ _ _ _ Result)).
 - exact (conj Scatter (conj Tail (ScoredChunk.stored _ _ _ _ Bits))).
Qed.
End Score.
