(* SHA's data permissions at a batch call, expressed entirely in terms of the
   original descriptors, this window, and the batch frame. *)
From Coq Require Import List ZArith Lia.
From Machine.core.theory Require Permissions.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require NativeHash HashEntry.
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
End Window.
