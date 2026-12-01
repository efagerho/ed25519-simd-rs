(* Each segment is checked under its own local footprint. Membership in the
   batch footprint uses the original descriptor index, including padded lanes. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls.
From Machine.core.theory Require Permissions BlockAccess GuardedRun.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.VerifyBatch Require Import Policy Return ScalarReject.
From Ed25519Simd.VerifyBatch Require EmptyCore ChunkBegin ScalarAccess RejectedPath.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Local Lemma code pol bias pc text e a bs : In (a,bs) (texts pol pc text) -> forall x,
 Permissions.within (bias+a) (Z.of_nat(length bs)) x=true -> G.executable (permissions pol bias pc text e) x=true.
Proof. intros I x X;apply BlockAccess.image_member with a bs;[exact I|now apply Permissions.within_spec]. Qed.

Section Batch.
Variables (pol:Equations.policy) (bias pc:Z) (text:list Z) (e:cpu).
Local Notation root:=(ScalarReject.permissions pol bias pc text e).
Local Notation covers:=(GuardedRun.includes root).

Local Ltac member := destruct pol;cbn [texts app In PrepareNative.scalar PrepareNative.common
 BatchScalar.scalar_code RejectDispatch.scatter];tauto.

Local Lemma stack a size : sp e-1136<=a -> a+size<=sp e+8 -> forall x,
 Permissions.within a size x=true -> G.readable root x=true.
Proof.
 intros A B x X;unfold permissions,readable;cbn [G.readable];repeat rewrite orb_true_iff.
 left;left;left;eapply Permissions.within_included;[exact A| |exact X];lia.
Qed.

Local Ltac stack_read := apply stack;unfold BatchScalar.common_top,Rows.frame,sp;destruct pol;lia.
Local Ltac image_read := apply code;member.

Lemma entry : covers (ChunkBegin.permissions (bias+pc) text).
Proof. split;[image_read|discriminate]. Qed.

Lemma empty : covers (EmptyCore.access (bias+pc) text (sp e)).
Proof. split;[image_read|stack_read]. Qed.

Lemma staging first n : (first+n=Scatter.count e)%nat ->
 covers (StageAccess.permissions (bias+pc) text (StageSelection.ranges (ChunkRows.base e first) n (Rows.frame e))).
Proof.
 intro Total;split;[image_read|intros x X].
 change (RegionAccess.in_regions (StageSelection.ranges (ChunkRows.base e first) n (Rows.frame e)) x=true) in X.
 unfold RegionAccess.in_regions,StageSelection.ranges in X;cbn [existsb] in X.
 repeat rewrite orb_true_iff in X;destruct X as [Row|[Slot|[Pad|F]]];try discriminate.
 - unfold permissions,readable;cbn [G.readable];repeat rewrite orb_true_iff;left;left;right.
   apply Permissions.within_spec in Row;apply Permissions.within_spec;unfold ChunkRows.base,ChunkRows.active in Row;lia.
 - revert x Slot;stack_read.
 - apply (stack (Rows.frame e) (if (n<?8)%nat then 320 else 0));[| |exact Pad];
    unfold Rows.frame,sp;destruct (n<?8)%nat;lia.
Qed.

Lemma scalar {w:BatchWindow.t} : (0<BatchWindow.remaining e)%nat -> covers (ScalarAccess.permissions pol bias e).
Proof.
 intro Live;apply GuardedRun.includes_join.
 - split;[|stack_read];intros x X;apply existsb_exists in X as (im & I & At).
   apply existsb_exists;exists im;split;[|exact At].
   destruct pol;cbn [ScalarAccess.wrappers In] in I;cbn [texts app In];
   unfold PrepareNative.common in I;tauto.
 - split;[change (forall x,Permissions.within (bias+PrepareNative.scalar) BatchScalar.scalar_size x=true -> G.executable root x=true);
     unfold BatchScalar.scalar_size;image_read|].
   intros x X;cbn [ScalarAccess.callee G.readable] in X;repeat rewrite orb_true_iff in X.
   destruct X as [[[Frame|Sigs]|Order]|Ret].
   + revert x Frame;stack_read.
   + apply existsb_exists in Sigs as (j & _ & Sig);unfold permissions,readable;cbn [G.readable].
     apply orb_true_iff;right;apply existsb_exists;exists (BatchWindow.row e j);split;[|exact Sig].
     apply in_seq;pose proof (BatchWindow.live_row e j Live);lia.
   + unfold permissions,readable;cbn [G.readable];repeat rewrite orb_true_iff;tauto.
   + revert x Ret;stack_read.
Qed.

Lemma rejection : covers (RejectedPath.permissions pol bias pc text e).
Proof.
 apply GuardedRun.includes_join.
 - destruct pol;cbn [UnwindAccess.access];
   split;first [apply code;cbn [texts app In PrepareNative.common];tauto
               |apply stack;unfold BatchScalar.common_top,Rows.frame,sp;cbn;lia].
 - apply GuardedRun.includes_join.
   + apply GuardedRun.includes_join;split;[image_read|discriminate|image_read|].
     intros x X;apply orb_true_iff in X as [Meta|Ret];[revert x Meta|revert x Ret];stack_read.
   + split;[image_read|stack_read].
Qed.
End Batch.
