(* All read and execute permissions are computed from the entry descriptors.
   A window may hash any of its eight borrowed message slices. *)
From Coq Require Import List Bool ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls.
From Machine.core.theory Require Permissions GuardedRun.
From Ed25519Simd.VerifyBatch Require Import Return BatchWindow.
From Ed25519Simd.VerifyBatch Require ReadyCore DecoderCore ScalarRejectAccess ScreenCoverage.
Local Open Scope Z_scope.

Section Batch.
Variables (pol:Equations.policy) (bias pc:Z) (text:list Z) (e:cpu).
Definition windows:=map (fun i=>@ReadyCore.permissions (at_memory i (mem e)) pol bias pc text e)
  (seq 0 (Scatter.count e)).
Definition permissions:=Permissions.join (Screened.permissions pol bias pc text e) (Permissions.union windows).
Definition requests p:=Screened.requests pol bias pc text e p \/ p=permissions.

Lemma scalar p : GuardedRun.includes (ScalarReject.permissions pol bias pc text e) p ->
 forall out, requests out -> GuardedRun.includes out p.
Proof.
 intros Sub out [Prior| ->];[exact (ScreenCoverage.scalar _ _ _ _ _ p Sub out Prior)|].
 destruct Sub as [F R];split;intros x X;apply orb_true_iff;left;apply orb_true_iff;left;auto.
Qed.

Lemma window {w:BatchWindow.t} n s t : (0<remaining e)%nat ->
 Machine.core.Access.run (Permissions.join (DecoderCore.screened_permissions pol bias pc text e)
   (ReadyCore.permissions pol bias pc text e)) (store_policy e) n s=Some t ->
 Machine.core.Access.run permissions (store_policy e) n s=Some t.
Proof.
 intros Live Run.
 assert (Member:In (@ReadyCore.permissions w pol bias pc text e) windows).
 { unfold windows;apply in_map_iff;exists (@first w);split.
   - destruct w;reflexivity.
   - apply in_seq;pose proof (BatchWindow.total e Live);lia. }
 destruct (GuardedRun.union_member _ _ Member) as [F R];destruct (ScreenCoverage.screening pol bias pc text e Live) as [F' R'].
 eapply Permissions.run_weaken_permissions;[| |exact Run];intros x X;apply orb_true_iff in X as [X|X];
   apply orb_true_iff;auto.
Qed.
End Batch.
