(* The decoder segment from the scalar return: copy both encodings, decode
   both points, combine the masks and branch, in one checked run on core
   states; then the window's end on either branch. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require State.
From Machine.core.theory Require Permissions.
From Ed25519 Require Optimized.
From Ed25519Simd.Zip215 Require ScatterBytes.
From Ed25519Simd.Decode Require Audit Object.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require BatchWindow Return LoadedImage ScalarReturn FinishEntry FinishSetup FinishPair EligibleLanes
 EligibilityFrame RejectedPath RejectNative ExitNative WindowRun ReadyCore HashLayout Image DispatchBounds ScoreSetup
 BatchDecode KeySquare PowerReturn DecoderSetupAccess DecoderRootCore DecoderRootAccess DecoderPairCore DecoderFrame
 BatchScalar Rows.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

(* [big] allows every fetch and read that [small] allows. *)
Definition covers (big small:G.permissions):=(forall x,G.executable small x=true -> G.executable big x=true) /\
 (forall x,G.readable small x=true -> G.readable big x=true).
Lemma covered big small pol n s t : covers big small -> G.run small pol n s=Some t -> G.run big pol n s=Some t.
Proof. intros [X R];apply Permissions.run_weaken_permissions;assumption. Qed.
Lemma covers_refl p : covers p p.
Proof. split;auto. Qed.
Lemma covers_left p q r : covers p r -> covers (Permissions.join p q) r.
Proof. intros [X R];split;intros x H;cbn;apply orb_true_iff;left;auto. Qed.
Lemma covers_right p q r : covers q r -> covers (Permissions.join p q) r.
Proof. intros [X R];split;intros x H;cbn;apply orb_true_iff;right;auto. Qed.
Lemma covers_join p q r : covers r p -> covers r q -> covers r (Permissions.join p q).
Proof. intros [X R] [X' R'];split;intros x H;cbn in H;apply orb_true_iff in H as [H|H];auto. Qed.
Lemma covers_union big L : (forall p,In p L -> covers big p) -> covers big (Permissions.union L).
Proof.
 induction L as [|p L IH];intros All;[split;intros x H;discriminate|].
 cbn [Permissions.union];destruct (All p (or_introl eq_refl)) as [X R];destruct (IH (fun q Q=>All q (or_intror Q))) as [X' R'].
 split;intros x H;cbn in H;apply orb_true_iff in H as [H|H];auto.
Qed.
Lemma covers_member L p : In p L -> covers (Permissions.union L) p.
Proof.
 induction L as [|q L IH];intros M;[contradiction|].
 destruct M as [<-|M];cbn [Permissions.union];[apply covers_left,covers_refl|apply covers_right,IH,M].
Qed.

Lemma decoder_aligned pol bias pc text e : caller_conditions pol bias pc text e -> (0<Scatter.count e)%nat ->
 (bias+DecoderFrame.origin) mod 64=0.
Proof.
 intros A N;destruct(batch_inputs _ _ _ _ _ A N) as [_ [_ [_ [_ [_ Entries]]]]].
 rewrite Z.add_mod,(Audit.load_alignment _ _ _ Entries),Z.add_0_l,Z.mod_mod by lia.
 exact (Decode.Audit.aligned_permutation_tables _ _ _ _ _ _ Decode.Object.assembled_decode_correct).
Qed.

Section Pair.
Context {iteration:BatchWindow.t}.

Variables (pol:Ed25519.Equations.policy) (bias pc:Z) (text:list Z) (e:State.state).
Hypotheses (adm:caller_conditions pol bias pc text e) (live:(0<Scatter.count e)%nat).
Local Notation policy := (Return.store_policy e).
Let site : LoadedImage.environment pol bias e :=
 LoadedImage.Environment (proj1 (batch_inputs _ _ _ _ _ adm live)) (callee_image _ _ _ _ _ adm live).
Hypothesis aligned : (bias+DecoderFrame.origin) mod 64=0.

Definition phases:=BatchDecode.copy_permissions bias e::PowerReturn.permissions pol bias e::
 DecoderSetupAccess.pair_phases bias (BatchDecode.source e false) (BatchDecode.source e true)
 (BatchDecode.point e false) (BatchDecode.point e true) (KeySquare.link_slot pol e).
Local Notation permitted:=(Permissions.union phases).
Definition key_permissions:=Permissions.join (Permissions.join permitted (DecoderRootCore.permissions pol bias e false))
 (DecoderRootAccess.comparisons bias (BatchDecode.point e false)).
Definition decoder_permissions:=Permissions.join key_permissions (Permissions.union (DecoderPairCore.phases pol bias e)).
Definition screened_permissions:=Permissions.join (Permissions.join decoder_permissions (DecoderPairCore.branch_permissions bias))
 (RejectedPath.permissions pol bias pc text e).

Local Notation screen_permissions:=(Permissions.join decoder_permissions (DecoderPairCore.branch_permissions bias)).
Lemma setup_covered : covers screen_permissions (FinishEntry.setup_permissions pol bias e).
Proof. apply covers_left,covers_left,covers_left,covers_left,covers_refl. Qed.
Lemma finish_covered : covers screen_permissions (Permissions.union (FinishPair.phases pol bias e)).
Proof.
 apply covers_union;intros p P;cbn [FinishPair.phases In] in P.
 destruct P as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
 - apply covers_left,covers_left,covers_left,covers_left.
   apply covers_member;cbn [phases DecoderSetupAccess.pair_phases In];tauto.
 - unfold FinishPair.finish_permissions;apply covers_join;[apply covers_join|].
   + apply covers_left,covers_left,covers_left,covers_right,covers_refl.
   + apply covers_left,covers_left,covers_right,covers_refl.
   + apply covers_left,covers_right,covers_member;cbn [DecoderPairCore.phases In];tauto.
 - apply covers_left,covers_right,covers_member;cbn [DecoderPairCore.phases In];tauto.
 - apply covers_left,covers_right,covers_member;cbn [DecoderPairCore.phases In];tauto.
 - apply covers_left,covers_right,covers_member;cbn [DecoderPairCore.phases In];tauto.
 - apply covers_right,covers_refl.
Qed.

(* From the scalar return through the five caller instructions after the decoder. *)
Theorem screen c : (0<BatchWindow.remaining e)%nat -> ScalarReturn.scalar_return pol bias e c -> State.reg c State.RAX<>0 ->
 exists n u,G.run screen_permissions policy n c=Some u /\ EligibleLanes.post pol bias e c u.
Proof.
 intros N R Live;destruct (FinishSetup.to_finish pol bias pc text e adm live aligned N c R Live) as (n & s & Setup & Entry).
 destruct (FinishPair.finished pol bias e site c s R Entry) as (m & u & Rest & Post).
 exists (n+m)%nat,u;split;[|exact Post].
 eapply Permissions.run_append;[exact (covered _ _ _ _ _ _ setup_covered Setup)|exact (covered _ _ _ _ _ _ finish_covered Rest)].
Qed.

Lemma window_done (reject_code:RejectNative.bound text (ScatterBytes.address-(pc+VerifyBatch.Image.offset VerifyBatch.Image.Continue)))
 (exit_code:ExitNative.bound text) c : Image.matches pc (destination pol) text -> DispatchBounds.bound pc text ->
 ScoreSetup.bound pol pc text -> (0<BatchWindow.remaining e)%nat ->
 ScalarReturn.scalar_return pol bias e c -> State.reg c State.RAX<>0 -> EligibilityFrame.context pol bias (bias+pc) e c ->
 exists n u,G.run (Permissions.join screened_permissions (ReadyCore.permissions pol bias pc text e)) policy n c=Some u /\
 ((forall j,(j<8)%nat -> ~EligibleLanes.candidate e j) -> G.run screened_permissions policy n c=Some u) /\
 WindowRun.finished pol bias pc e u.
Proof.
 intros Shape Code Scorer N R Live Ctx.
 destruct (screen c N R Live) as (n & u & Run & Post).
 pose proof (batch_inputs _ _ _ _ _ adm live) as [P [_ [[Fit Sep] [_ [Idx _]]]]].
 pose proof (EligibilityFrame.restore pol bias (bias+pc) e c u P Ctx Post) as Ctx'.
 destruct (Z.eq_dec (State.reg u State.R14) 0) as [Zero|Active].
 - destruct Ctx' as [Links Outputs Meta Caller Inputs].
   destruct P as [[[S0 S1] _] [[C0 C1] _] _ Dis _ _];unfold ByteRanges.disjoint in Dis.
   assert (Orig:forall x,~Return.writable e x -> State.byte u x=State.byte e x).
   { intros x X;rewrite (EligibleLanes.kept _ _ _ _ _ Post x);[apply (ScalarReturn.original _ _ _ _ R),X|].
     intro T;apply X;unfold EligibleLanes.touched in T;
     unfold Return.writable,Return.span,BatchScalar.common_top,Rows.frame,Return.sp in *;destruct pol;lia. }
   destruct (RejectedPath.rejected pol bias pc text e site reject_code exit_code Fit (entry_text _ _ _ _ _ adm) Sep N Idx true u
     ltac:(rewrite (EligibleLanes.destination _ _ _ _ _ Post),Zero;reflexivity) (EligibleLanes.stack _ _ _ _ _ Post)
     ltac:(intro H;discriminate H) Links Outputs Meta Caller Inputs Orig) as (m & v & Rej & End).
   assert (Full:G.run screened_permissions policy (n+m) c=Some v) by exact (Permissions.run_join _ _ _ _ _ _ _ _ Run Rej).
   exists (n+m)%nat,v;split;[|split;[intros _;exact Full|]].
   { eapply Permissions.run_weaken_permissions;[| |exact Full];intros x X;apply orb_true_iff;now left. }
   apply WindowRun.rejected_outputs;[|exact End].
   intros j J _ Sig;apply (proj2 (EligibleLanes.live_branch _ _ _ _ _ Post));[|exact Zero].
   exists j;split;[exact J|apply HashLayout.candidate_of with (pol:=pol);apply Optimized.accepted_eligible,Sig].
 - destruct (ReadyCore.window_done pol bias pc text e adm live c u Shape Code Scorer N aligned R Post Ctx' Active)
     as (m & v & Rest & End).
   exists (n+m)%nat,v;split;[|split;[|exact End]].
   + eapply Permissions.run_append.
     * eapply Permissions.run_weaken_permissions;[| |exact Run];intros x X;apply orb_true_iff;left;apply orb_true_iff;now left.
     * eapply Permissions.run_weaken_permissions;[| |exact Rest];intros x X;apply orb_true_iff;now right.
   + intros None;exfalso;destruct (proj1 (EligibleLanes.live_branch _ _ _ _ _ Post) Active) as (j & J & On);exact (None j J On).
Qed.
End Pair.
