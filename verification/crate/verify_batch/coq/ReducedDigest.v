(* The radix-16 recoding's frame below the candidate's stack slots. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Machine.core.theory Require ByteRanges.
From Ed25519Simd.Radix16 Require Audit LinkedBytes.
From Ed25519Simd.Scalar Require ObjectBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage.
From Ed25519Simd.VerifyBatch Require ScorerNative.
Import ListNotations. Local Open Scope Z_scope.
Module D := Ed25519Simd.Radix16.Audit.
Local Notation pc := Radix16.LinkedBytes.wrapper_pc.
Local Notation helper := Radix16.LinkedBytes.reducer_pc.
Local Notation text := Radix16.LinkedBytes.symbol_bytes.
Local Notation code := Scalar.ObjectBytes.symbol_bytes.
Local Notation n := (D.size text).

(* The digest buffer, below the candidate's two saves and its CALL slot. *)
Definition dst e:=ScorerNative.buffer (Rows.frame e-8)-544.
Local Notation d := dst.
Lemma wrapper_image pol:In (pc,text) (children pol).
Proof. apply in_or_app;left;do 9 right;left;reflexivity. Qed.
Lemma helper_image pol : In (helper,code) (children pol).
Proof. apply in_or_app;left;do 10 right;left;reflexivity. Qed.

(* Derive both nested stack slots and the entire output buffer from the
   production allocation. The reducer needs no additional placement premise. *)
Lemma frame e : Return.placement e ->
 sp e-16384<=d e-24 /\ d e+512<=Rows.frame e /\ Rows.frame e+512<=sp e /\
 (d e-8) mod 16=8.
Proof.
 intro P;unfold dst,ScorerNative.buffer.
 pose proof(Z.mod_pos_bound (Rows.frame e-8-40) 64 ltac:(lia)) as Gap.
 pose proof(Z.div_mod (Rows.frame e-8-40) 64 ltac:(lia)) as Q.
 repeat split;try (unfold Rows.frame,sp in *;lia).
 replace (Rows.frame e-8-40-(Rows.frame e-8-40) mod 64-1280-544-8)
  with (8+(4*((Rows.frame e-8-40)/64)-115)*16) by lia.
 rewrite Z.mod_add by lia;reflexivity.
Qed.
Lemma layout pol bias e : LoadedImage.environment pol bias e ->
 D.placement (d e-8) (d e) (Rows.frame e) (bias+pc) n (bias+helper) (D.size code).
Proof.
 intros Site;pose proof Site as [P I];destruct(frame _ P) as [Low [Gap [High Al]]];destruct(stack_ok _ P) as [[S T] _].
 assert (Away:forall a bs,In (a,bs) (children pol) -> 0<D.size bs ->
   forall base len,sp e-16384<=base -> base+len<=sp e -> 0<len ->
   disjoint base len (bias+a) (D.size bs)).
 { intros a bs A B base len U V L;apply ByteRanges.disjoint_of_exclusion;[exact L|exact B|].
   intros x X Inside;apply (immutable _ _ _ _ I x);[left;exists a,bs;auto|left;unfold span;lia]. }
 constructor;try exact Al;try (unfold fits64,disjoint;lia).
 intros a len [E|[E|[]]];injection E as <- <-.
 all: split;[apply (symbols _ _ _ _ I);apply wrapper_image || apply helper_image|].
 all: repeat apply conj;apply Away;try apply wrapper_image;try apply helper_image;try lia;vm_compute;reflexivity.
Qed.
