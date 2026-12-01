(* The candidate uses the returned 64-byte challenges in place, calls the
   digest-to-radix16 routine, then passes its 512 signed digits to the ladder. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds sym.regions.ByteMemory.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Policy Basics Program BlockWalk.
From Machine Require Import sym.cursors.Related sym.cursors.Correspond.
From Machine Require sym.cursors.CoreWrites sym.cursors.CursorProgram sym.regions.RegionABI sym.cursors.StateView.
From Ed25519Simd.VerifyBatch Require Import Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require LinkedCore CandidateAccess.
From Ed25519Simd.VerifyBatch Require ReducedDigest LadderEntry.
Local Open Scope Z_scope.
Module D:=Ed25519Simd.Radix16.Audit.

Section Candidate.
Context {window:BatchWindow.t}.
Variables (pol:Equations.policy) (bias:Z) (e:cpu).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation cur:=(CursorProgram.at_cursor e (Return.writable e)).
Local Notation policy:=(Return.store_policy e).
Local Notation d:=(CandidateDigest.dst e).

Theorem reduce p q bank s : CandidateEntry.entry pol bias e p -> CandidateDigest.entry pol bias e p q ->
 cur q bank s -> exists n t returned,Machine.core.Access.run (CandidateAccess.permissions pol bias e) policy n s=Some t /\
 cur returned (State.kmasks t) t /\ ReducedDigest.returned pol bias e q returned.
Proof.
 intros Candidate E Cur;pose proof Cur as [IP [WF [Paid R]]];pose proof (LoadedImage.site_placement site) as Layout.
 assert (SP:State.reg s State.RSP=d-8) by (rewrite (rd_reg _ _ _ _ WF R);exact (CandidateDigest.stack _ _ _ _ _ E)).
 assert (DI:State.reg s State.RDI=d) by (rewrite (rd_reg _ _ _ _ WF R);exact (CandidateDigest.output _ _ _ _ _ E)).
 assert (SI:State.reg s State.RSI=Rows.frame e) by (rewrite (rd_reg _ _ _ _ WF R);exact (CandidateDigest.input _ _ _ _ _ E)).
 pose proof (D.core_return _ _ _ _ Radix16.Object.assembled_digest_to_radix16_correct bias s) as Call.
 cbv zeta in Call;rewrite SP,DI,SI in Call;rewrite (CandidateDigest.pc _ _ _ _ _ E) in IP.
 destruct (Call (LinkedCore.loaded _ _ _ site _ _ _ _ _ Cur (CandidateDigest.in_image pol))
   (LinkedCore.loaded _ _ _ site _ _ _ _ _ Cur (ReducedDigest.helper_image pol)) IP (ReducedDigest.layout _ _ _ site))
   as (n & t & Checked & [Back [Stack Saved]] & Digits).
 pose proof (Machine.core.theory.Permissions.run_erases _ _ _ _ _ Checked) as Steps.
 assert (Policy:forall x,State.writable (D.store_policy s) x=true <-> D.writable (d-8) d x).
 { intro x;unfold D.store_policy,RegionABI.buffers_policy,D.writable;cbn [State.writable].
   rewrite SP,DI,orb_true_iff,!RegionABI.between_spec;reflexivity. }
 destruct (ReducedDigest.frame _ Layout) as [Low [Gap [High Align]]].
 assert (Lend:forall x,State.writable (D.store_policy s) x=true -> Return.writable e x).
 { intros x H;apply Policy in H;left;unfold D.writable,Return.span,Rows.frame,Return.sp in *;lia. }
 destruct (CoreWrites.handoff _ _ _ _ _ _ _ _ Lend Cur Steps) as (ws & _ & At).
 set (ret:=CoreWrites.resume q t ws) in *.
 assert (Keep:LinkedCalls.preserved (fun x=>~D.writable (d-8) d x) (mem(machine q)) (mem(machine ret))).
 { intros x X;change (State.byte t x=mem(machine q) x);rewrite <-(rd_mem _ _ _ _ WF R).
   rewrite (Machine.core.theory.Policy.run_confined _ _ _ _ Steps);[reflexivity|].
   apply Bool.not_true_is_false;intro B;apply X,Policy,B. }
 assert (Math:forall j,(j<8)%nat -> let ds:=D.signed_digits (mem(machine ret)) d j in
   Forall (fun v=> -8<=v<8) ds /\ Radix.number 16 ds=Scalar.ScalarSpec.lane_input (buffer_words (mem(machine q)) (Rows.frame e)) j mod Curve25519.Scalar.L).
 { intros j J;cbv zeta;specialize (Digits j J);cbv zeta in Digits;split;[exact (proj1 Digits)|].
   change (mem(machine ret)) with (State.byte t);rewrite (proj2 Digits);f_equal;unfold Scalar.ScalarSpec.lane_input;f_equal;apply map_ext;intro i;
   unfold RegionABI.words,buffer_words;apply (preserved_read 8 (fun _=>True));[intros x _;apply (rd_mem _ _ _ _ WF R)|auto]. }
 destruct (ReducedDigest.payload _ _ _ _ _ _ Layout Candidate E Keep Math) as [Value Buffers].
 exists n,t,ret;split.
 { eapply Machine.core.theory.Permissions.run_weaken;[| | |exact Checked].
   - intros x X;apply Return.store_policy_spec,Lend,X.
   - apply CandidateAccess.digest_fetch.
   - apply (CandidateAccess.digest_read _ _ _ _ Layout SP DI SI). }
 split;[exact At|constructor].
 - change (State.rip t=CandidateDigest.origin pol bias+29);rewrite Back,SP,(rd_word _ _ _ _ WF R);exact (CandidateDigest.link _ _ _ _ _ E).
 - exact (proj1(proj2(proj2 At))).
 - change (State.reg t State.RSP=d);rewrite Stack,SP;replace (d-8+8) with d by ring.
   apply Basics.w64_small;destruct (Return.stack_ok _ Layout) as [[A B] _];unfold Rows.frame,Return.sp in *;lia.
 - intros g [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];match goal with |- regs (machine _) ?i = ?rhs =>
     change (State.reg t (ProgramLayout.gpr_nat i)=rhs);rewrite Saved by (simpl;tauto);
     exact (rd_reg _ _ _ _ WF R (ProgramLayout.gpr_nat i)) end.
 - exact Keep.
 - apply StateView.words.
 - exact Value.
 - exact Buffers.
Qed.
End Candidate.

Section Call.
Context {window:BatchWindow.t}.
Variables (pol:Equations.policy) (bias:Z) (e:cpu).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation cur:=(CursorProgram.at_cursor e (Return.writable e)).
Local Notation policy:=(Return.store_policy e).

Theorem ladder p bank s : CandidateEntry.entry pol bias e p -> cur p bank s ->
 exists n t ladder before bank_out,Machine.core.Access.run (CandidateAccess.permissions pol bias e) policy n s=Some t /\
   cur ladder bank_out t /\ LadderEntry.entry pol bias e before ladder /\
   exists digest,CandidateDigest.entry pol bias e p digest /\ ReducedDigest.returned pol bias e digest before.
Proof.
 intros C Start.
 destruct (CandidateDigest.checked _ _ _ _ site C) as (q & Send & Entry).
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (ScoreStart.candidate_image pol) Start
    (CandidateDigest.writes _ _ _ _ _ Entry) Send) as (u & Call & At).
 destruct (reduce _ _ _ site _ _ _ _ C Entry At) as (n & v & back & Reduced & Here & Ret).
 destruct (LadderEntry.checked _ _ _ _ _ _ site C Entry Ret) as (ladder & Go & L).
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (ScoreStart.candidate_image pol) Here
   (LadderEntry.writes _ _ _ _ _ L) Go) as (t & To & Next).
 exists (8+(n+7))%nat,t,ladder,back,(State.kmasks v);split.
 - eapply Permissions.run_append.
   + eapply (CandidateAccess.guard _ _ _ site _ _ _ _ _ _ _ (CandidateAccess.send _ _ _ (LoadedImage.site_placement site)) Start);
       [rewrite (CandidateEntry.at_call _ _ _ _ C);ring| |exact Call].
     rewrite (rd_reg _ _ _ _ (CandidateEntry.words _ _ _ _ C) (proj2(proj2(proj2 Start))));exact (CandidateEntry.inputs _ _ _ _ C).
   + eapply Permissions.run_append;[exact Reduced|].
     eapply (CandidateAccess.guard _ _ _ site _ _ _ _ _ _ _ (CandidateAccess.to_ladder _ _ _ (LoadedImage.site_placement site)) Here);
       [exact (ReducedDigest.back _ _ _ _ _ Ret)| |exact To].
     rewrite (rd_reg _ _ _ _ (ReducedDigest.words _ _ _ _ _ Ret) (proj2(proj2(proj2 Here)))).
     change (regs(machine back) 12%nat=Rows.frame e+768);rewrite (ReducedDigest.saved _ _ _ _ _ Ret) by (cbv [SysV.sysv_saved In];tauto).
     exact (CandidateDigest.pointers _ _ _ _ _ Entry).
 - split;[exact Next|split;[exact L|now exists q]].
Qed.
End Call.
