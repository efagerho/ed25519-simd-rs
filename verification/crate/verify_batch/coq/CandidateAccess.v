(* Read permissions of the scorer's double-scalar candidate, fixed before
   its first PUSH. All mutable inputs are in the batch stack and scratch.
   The two immutable tables are the Rust entry arguments. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Bits State Access.
From Machine.core.theory Require Permissions BlockAccess.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Zip215 Require CandidateBytes.
From Ed25519Simd.Radix16 Require Audit LinkedBytes.
From Ed25519Simd.Scalar Require ObjectBytes.
From Ed25519Simd.FullLadder Require Audit.
From Ed25519Simd.VerifyBatch Require Import Policy Return.
From Ed25519Simd.VerifyBatch Require ReducedDigest.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Definition texts (pol:Equations.policy):= [(Zip215.CandidateBytes.address,Zip215.CandidateBytes.symbol_bytes);
 (Radix16.LinkedBytes.wrapper_pc,Radix16.LinkedBytes.symbol_bytes);
 (Radix16.LinkedBytes.reducer_pc,Scalar.ObjectBytes.symbol_bytes)] ++ FullLadder.Audit.texts.
Definition data e := [(sp e-16384,16384);(scratch e,25344);(State.reg e State.R9,273*120);(State.reg e State.R8,17*160)].
Definition permissions pol bias e:=G.Permissions (BlockAccess.image_byte bias (texts pol)) (RegionAccess.in_regions (data e)).
Local Lemma stack e x : sp e-16384<=x<sp e -> RegionAccess.in_regions (data e) x=true.
Proof. intro H;eapply RegionAccess.byte_region;[left;reflexivity|lia]. Qed.
Local Lemma scratch_byte e x : scratch e<=x<scratch e+25344 -> RegionAccess.in_regions (data e) x=true.
Proof. intro H;eapply RegionAccess.byte_region;[right;left;reflexivity|lia]. Qed.
Local Lemma affine e x : State.reg e State.R9<=x<State.reg e State.R9+273*120 -> RegionAccess.in_regions (data e) x=true.
Proof. intro H;eapply RegionAccess.byte_region;[do 2 right;left;reflexivity|exact H]. Qed.
Local Lemma identity e x : State.reg e State.R8<=x<State.reg e State.R8+17*160 -> RegionAccess.in_regions (data e) x=true.
Proof. intro H;eapply RegionAccess.byte_region;[do 3 right;left;reflexivity|exact H]. Qed.
Lemma digest_read pol bias e c : Return.placement e ->
 State.reg c State.RSP=ReducedDigest.dst e-8 -> State.reg c State.RDI=ReducedDigest.dst e ->
 State.reg c State.RSI=Rows.frame e -> forall pc bs target child x,
 G.readable (Radix16.Audit.permissions c pc bs target child) x=true ->
 G.readable (permissions pol bias e) x=true.
Proof.
 intros Place SP DI SI pc bs addr child x Read;apply existsb_exists in Read as [[a n] [Member X]];apply Permissions.within_spec in X.
 destruct (ReducedDigest.frame _ Place) as [Lo [Gap [Hi _]]].
 destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;apply stack;rewrite ?SP,?DI,?SI in X;unfold Rows.frame,sp in *;lia.
Qed.
Lemma digest_fetch pol bias c e x : G.executable (Radix16.Audit.permissions c
 (bias+Radix16.LinkedBytes.wrapper_pc) Radix16.LinkedBytes.symbol_bytes
 (bias+Radix16.LinkedBytes.reducer_pc) Scalar.ObjectBytes.symbol_bytes) x=true ->
 G.executable (permissions pol bias e) x=true.
Proof.
 intro H;apply existsb_exists in H as [[a n] [Member X]];apply Permissions.within_spec in X.
 destruct Member as [Eq|[Eq|[]]];injection Eq as <- <-;eapply BlockAccess.image_member;
 [right;left;reflexivity|exact X|do 2 right;left;reflexivity|exact X].
Qed.
