(* The live window from the state the decoder segment reaches: the key-table
   call, publication, SHA-512, the scorer and scatter and the window
   decision, proved on the core machine (WindowNative). *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions BlockAccess ByteRanges.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar Audit.
From Ed25519Simd.VerifyBatch Require WindowNative EligibilityFrame EligibleLanes WindowRun DispatchBounds ScoreSetup DecoderFrame
 TableEntry PublishAccess DispatchAccess HashCallCore ScalarReturn.
From Ed25519Simd.KeyTable Require IdentityAccess NativeBuilder.
Import ListNotations. Local Open Scope Z_scope.

(* The decoder segment's records at the CALL of the table builder give WindowNative.ready. *)
Section Glue.
Context {window:BatchWindow.t}.
Lemma ready_of_post bias pc e c u : placement e -> ScalarReturn.scalar_return Equations.Zip215 bias e c ->
 EligibleLanes.post Equations.Zip215 bias e c u -> EligibilityFrame.context Equations.Zip215 bias (bias+pc) e u ->
 State.reg u State.R14<>0 -> WindowNative.ready bias pc e u.
Proof.
 intros Place S P [Links Outs Meta Caller Layout] Live;pose proof (scratch_stack _ Place) as Apart;constructor;try apply P.
 - rewrite (EligibleLanes.destination _ _ _ _ _ P);unfold EligibleLanes.next;rewrite (proj2 (Z.eqb_neq _ _) Live);reflexivity.
 - intros j J;pose proof (ScalarReturn.scalar_digits _ _ _ _ S j J) as D;cbv zeta in D|-*.
   replace (Ed25519Simd.Radix16.Audit.signed_digits (State.byte u) (scratch e+512) j) with (ScalarReturn.digits e c j);[exact D|].
   unfold ScalarReturn.digits,Ed25519Simd.Radix16.Audit.signed_digits;apply map_ext_in;intros k K;apply in_seq in K.
   rewrite (EligibleLanes.kept _ _ _ _ _ P);[reflexivity|unfold EligibleLanes.touched,ByteRanges.disjoint,common_top,Rows.frame,sp in *;destruct Apart;lia].
 - exact Links.
 - exact Outs.
 - exact Meta.
 - exact Caller.
 - exact Layout.
 - intros x X;rewrite (EligibleLanes.kept _ _ _ _ _ P);[exact (ScalarReturn.original _ _ _ _ S x X)|].
   intro T;apply X;unfold EligibleLanes.touched in T;unfold writable,span,common_top,Rows.frame,sp in *;lia.
Qed.
End Glue.

Section Route.
Context {window:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias pc:Z) (text:list Z) (e:State.state).
Hypotheses (adm:caller_conditions pol bias pc text e) (live:(0<Scatter.count e)%nat).
Local Notation policy:=(Return.store_policy e).

Definition table_permissions:=Permissions.join (BlockAccess.text_only (bias+TableEntry.site) PrepareChunk.CommonBytes.symbol_bytes)
 (IdentityAccess.permissions bias).
Definition dispatch_permissions:=match pol with
 | Equations.Zip215=>DispatchAccess.hash_permissions (bias+pc) text (Rows.frame e) end.
Definition permissions:=Permissions.join table_permissions
 (Permissions.join (KeyTable.NativeBuilder.permissions bias (TableEntry.frame pol e) (TableEntry.point e) (TableEntry.tables e))
 (Permissions.join (Permissions.join (PublishAccess.permissions bias (BatchScalar.common_top pol e)) dispatch_permissions)
   (@HashCallCore.publication_permissions window pol bias pc text e (fun _=>true)))).

Theorem window_done c u : Image.matches pc (destination pol) text -> DispatchBounds.bound pc text ->
 ScoreSetup.bound pol pc text -> (0<BatchWindow.remaining e)%nat -> (bias+DecoderFrame.origin) mod 64=0 ->
 ScalarReturn.scalar_return pol bias e c -> EligibleLanes.post pol bias e c u ->
 EligibilityFrame.context pol bias (bias+pc) e u -> State.reg u State.R14<>0 ->
 exists n v,Machine.core.Access.run permissions policy n u=Some v /\ WindowRun.finished pol bias pc e v.
Proof.
 intros Shape Code Scorer N Al S P C Live;unfold permissions,dispatch_permissions,table_permissions;destruct pol.
 destruct (batch_inputs _ _ _ _ _ adm live) as [Place _].
 exact (WindowNative.live_window bias pc text e adm N Shape (proj1 (proj1 Code)) (proj1 Scorer) Al u
   (ready_of_post bias pc e c u Place S P C Live)).
Qed.
End Route.
