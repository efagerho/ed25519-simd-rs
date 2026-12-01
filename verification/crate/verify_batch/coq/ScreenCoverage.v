(* Relate each local guard to the footprint stated on the original Rust
   inputs. Only the copied encoding pointers are indexed by the window. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls.
From Machine.core.theory Require Permissions BlockAccess GuardedRun.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.VerifyBatch Require Import Return Screened.
From Ed25519Simd.VerifyBatch Require DecoderCore ScalarRejectAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Section Window.
Context {window:BatchWindow.t}.
Variables (pol:Equations.policy) (bias pc:Z) (text:list Z) (e:cpu).
Local Notation root:=(Screened.permissions pol bias pc text e).
Local Notation narrow:=(ScalarReject.permissions pol bias pc text e).
Local Notation covers:=(GuardedRun.includes root).
Local Notation stack:=(KeySquare.link_slot pol e).
Local Notation imgs:=ProductAccess.images.

Local Lemma narrow_reads p : GuardedRun.includes narrow p -> covers p.
Proof. intros [F R];split;intros x X;apply orb_true_iff;left;auto. Qed.
Lemma scalar p : GuardedRun.includes narrow p -> forall out,Screened.requests pol bias pc text e out ->
 GuardedRun.includes out p.
Proof.
 intros [F R] out [Bad|Bad];[split;assumption|split;intros x X;apply orb_true_iff;left;auto].
Qed.
Local Ltac member:=cbn [Screened.images In];tauto.
Local Lemma image a bs : In (a,bs) Screened.images -> forall x,
 Permissions.within (bias+a) (Z.of_nat(length bs)) x=true -> G.executable root x=true.
Proof.
 intros I x X;apply orb_true_iff;right;eapply BlockAccess.image_member;[exact I|now apply Permissions.within_spec].
Qed.
Local Lemma children x : BlockAccess.image_byte bias imgs x=true -> G.executable root x=true.
Proof.
 intro X;apply orb_true_iff;right;apply existsb_exists in X as (im & I & X);apply existsb_exists;exists im;split;[|exact X].
 cbn [ProductAccess.images In] in I;cbn [Screened.images In];tauto.
Qed.

Local Definition region a n:=forall x,Permissions.within a n x=true -> G.readable root x=true.
Local Lemma inside a n b m : In (b,m) (Screened.ranges bias e) -> b<=a -> a+n<=b+m -> region a n.
Proof.
 intros In L H x X;apply orb_true_iff;right;apply orb_true_iff;left.
 eapply RegionAccess.byte_region;[exact In|apply Permissions.within_spec in X;lia].
Qed.
Local Lemma regions rs : Forall (fun r=>region (fst r) (snd r)) rs ->
 forall x,RegionAccess.in_regions rs x=true -> G.readable root x=true.
Proof. intros All x X;apply existsb_exists in X as ([a n] & I & X);apply Forall_forall with (x:=(a,n)) in All;auto. Qed.
Local Ltac room := cbv beta iota zeta delta [fst snd DecoderFinish.power_offset BatchDecode.point BatchDecode.point_offset
 BatchDecode.source BatchDecode.source_offset DecoderInputAccess.field DecoderInputAccess.indices DecoderInputAccess.base];
 first [solve [eapply inside with (b:=sp e-4096) (m:=4104);[now left|lia|lia]]
       |solve [eapply inside with (b:=scratch e) (m:=3584);[now right;left|lia|lia]]
       |solve [eapply inside with (b:=bias+Decode.HelperBytes.address+0xde0) (m:=104);[now do 2 right;left|lia|lia]]
       |solve [eapply inside with (b:=bias+Decode.DecoderBytes.address+0xb00) (m:=168);[now do 3 right;left|lia|lia]]].
Local Ltac bytes := apply regions;repeat (apply Forall_cons;[solve [room]|]);apply Forall_nil.
Local Ltac fetch := first [exact children|apply image;member].
Local Ltac common := split;[fetch|bytes].
Local Lemma source : (0<BatchWindow.remaining e)%nat -> covers (BatchDecode.copy_permissions bias e).
Proof.
 intro N;split;[apply image;member|apply regions;constructor].
 - cbn [fst snd];apply inside with (b:=sp e-4096) (m:=4104);[now left|unfold Rows.frame,sp;lia|unfold Rows.frame,sp;lia].
 - apply Forall_forall;intros [a n] I;apply in_flat_map in I as (j & J & I).
   pose proof (BatchWindow.live_row e j N) as Bound.
   destruct I as [Eq|[Eq|[]]];injection Eq as <- <-;cbn [fst snd];intros x X;
     apply orb_true_iff;right;apply orb_true_iff;right;apply existsb_exists;exists (BatchWindow.row e j).
   all: split;[apply in_seq;lia|unfold Screened.encoded;apply orb_true_iff;auto].
Qed.

Local Lemma square sig : covers (DecoderSquareAccess.permissions bias (BatchDecode.point e sig) stack).
Proof. pose proof(KeySquare.depth pol e);destruct sig;common. Qed.
Local Lemma scale sig : covers (DecoderSetupAccess.permissions bias (BatchDecode.point e sig) stack).
Proof. pose proof(KeySquare.depth pol e);destruct sig;common. Qed.
Local Lemma encoding sig : covers (DecoderInputAccess.encoding bias (BatchDecode.source e sig)).
Proof. destruct sig;common. Qed.
Local Lemma constants : covers (DecoderInputAccess.entry bias).
Proof. common. Qed.
Local Lemma glue : covers (DecoderSetupAccess.glue bias).
Proof. split;[fetch|discriminate]. Qed.
Local Lemma power : covers (PowerReturn.permissions pol bias e).
Proof.
 split;[apply image;member|].
 change (forall x,RegionAccess.in_regions [(scratch e+1984,320);(scratch e+3264,320);(stack+8,640);
   (stack-1928+1928-1936,1944)] x=true -> G.readable root x=true).
 pose proof(KeySquare.depth pol e);bytes.
Qed.
Local Lemma root_test sig : covers (DecoderRootCore.permissions pol bias e sig).
Proof. pose proof(KeySquare.depth pol e);destruct sig;common. Qed.
Local Lemma mask sig : covers (DecoderRootAccess.comparisons bias (BatchDecode.point e sig)).
Proof. destruct sig;common. Qed.
Local Lemma finish sig : covers (DecoderFinishCore.permissions pol bias e sig).
Proof. pose proof(KeySquare.depth pol e);destruct sig;common. Qed.
Local Lemma restore : covers (DecoderExitAccess.permissions bias (DecoderSpills.top pol e)).
Proof.
 split;[exact children|apply inside with (b:=sp e-4096) (m:=4104);[now left| |]];
   unfold DecoderSpills.top,BatchScalar.common_top,Rows.frame,sp;destruct pol;lia.
Qed.

Lemma screening : (0<BatchWindow.remaining e)%nat -> covers (DecoderCore.screened_permissions pol bias pc text e).
Proof.
 intro N.
 Local Ltac join := apply GuardedRun.includes_join.
 unfold DecoderCore.screened_permissions,DecoderCore.decoder_permissions,DecoderCore.key_permissions.
 join;[join;[join|split;[fetch|discriminate]]|apply narrow_reads,ScalarRejectAccess.rejection].
 - join;[join;[|apply root_test]|apply mask].
   unfold DecoderCore.phases,DecoderSetupAccess.pair_phases;apply GuardedRun.includes_union.
   repeat first [apply Forall_cons;[solve [apply source,N|apply power|apply constants|apply encoding|apply square|apply scale|apply glue]|]|apply Forall_nil].
 - unfold DecoderPairCore.phases;apply GuardedRun.includes_union.
   constructor;[apply finish|constructor;[apply glue|constructor;[join;[join;[apply root_test|apply mask]|apply finish]|constructor;[apply restore|constructor]]]].
Qed.
End Window.
