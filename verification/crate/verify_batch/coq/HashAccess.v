(* SHA's data permissions at a batch call, expressed entirely in terms of the
   original descriptors, this window, and the batch frame. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory.
From Machine.core Require State.
From Machine.core.theory Require Permissions.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Sha512Challenge Require CallFrame CoreSetup Output.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require NativeHash.
Import ListNotations. Local Open Scope Z_scope.

Section Window.
Context {window:BatchWindow.t}.
Definition ranges bias e (on:nat->bool) :=
 let f:=Rows.frame e in
 let bp:=f-16 in let stack:=bp-bp mod 64-704 in
 [(bias+NativeHash.literal,832);(Return.scratch e+256,256);(Return.scratch e,256);
  (f+640,64);(f+704,64);(stack-8,f-stack+8)] ++
 map (fun j=>(NativeHash.field e j 16,if on j then NativeHash.field e j 24 else 0)) (seq 0 8).
Definition permissions bias e on:=Machine.core.Access.Permissions
 (Permissions.within (bias+HashEntry.callee) (Z.of_nat(length NativeHash.code)))
 (RegionAccess.in_regions (ranges bias e on)).

(* A disabled lane contributes an empty interval. The union of the eight
   original message slices covers every mask the decoder can produce. *)
Lemma all_messages bias e on x :
 Machine.core.Access.readable (permissions bias e on) x=true ->
 Machine.core.Access.readable (permissions bias e (fun _=>true)) x=true.
Proof.
 unfold permissions,ranges,RegionAccess.in_regions;cbn [Machine.core.Access.readable].
 rewrite !existsb_app;intros H;apply Bool.orb_true_iff in H as [H|H];apply Bool.orb_true_iff;[now left|right].
 apply existsb_exists in H as (r & Member & Inside);apply in_map_iff in Member as (j & <- & J).
 destruct (on j);[|apply Permissions.within_spec in Inside;lia].
 apply existsb_exists;exists (NativeHash.field e j 16, NativeHash.field e j 24);split;[|exact Inside].
 apply in_map_iff;exists j;auto.
Qed.

Lemma reads bias pc e p q ks s on :
 HashEntry.entry bias pc e p q -> cursor_at e q ks s ->
 (forall j,(j<8)%nat -> HashLengths.enabled e (machine p) j=on j) ->
 forall x, Sha512Challenge.CallFrame.readable s (bias+NativeHash.literal) x=
   Machine.core.Access.readable (permissions bias e on) x.
Proof.
 intros E [_ [WF [_ R]]] Mask x.
 destruct (HashEntry.args _ _ _ _ _ E) as [SP [_ [SI [DX [CX R8]]]]].
 unfold Sha512Challenge.CallFrame.readable,permissions,RegionAccess.in_regions;
   cbn [Machine.core.Access.readable];f_equal;unfold ranges;f_equal.
 - unfold Sha512Challenge.CallFrame.regions,Sha512Challenge.CoreSetup.stack,Sha512Challenge.CoreSetup.bp.
   rewrite !(rd_reg _ _ _ _ WF R).
   repeat match goal with |- context[Correspond.gn ?r] =>
     let i:=eval vm_compute in (Correspond.gn r) in change (Correspond.gn r) with i end.
   rewrite SP,SI,DX,CX,R8.
   replace (Rows.frame e-8-8) with (Rows.frame e-16) by ring.
   set (stack:=Rows.frame e-16-(Rows.frame e-16) mod 64-704).
   now replace (Rows.frame e-8-stack+16) with (Rows.frame e-stack+8) by ring.
 - apply map_ext_in;intros j J;apply in_seq in J.
   unfold Sha512Challenge.CallFrame.message_region;rewrite !(rd_word _ _ _ _ WF R),!(rd_reg _ _ _ _ WF R).
   change (Correspond.gn State.RCX) with 1%nat.
   rewrite (HashEntry.messages _ _ _ _ _ E j ltac:(lia)).
   f_equal;change (Output.message_length (machine q) j=if on j then NativeHash.field e j 24 else 0).
   rewrite (HashEntry.lengths _ _ _ _ _ E j ltac:(lia));unfold HashLengths.length.
   now rewrite Mask by lia.
Qed.
End Window.
