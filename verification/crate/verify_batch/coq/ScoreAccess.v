(* Permissions of the ZIP scorer, rooted in the batch ABI. The torsion
   helper also contains read-only qwords used by RIP-relative operands. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Access.
From Machine.core.theory Require Permissions BlockAccess.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Decode Require HelperBytes.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require CandidateAccess ScoreSetup.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation addr:=(ScoreSetup.callee Equations.Zip215).
Local Notation code:=(ScoreSetup.code Equations.Zip215).
Local Notation helper:=Decode.HelperBytes.address.
Local Notation literals:=Decode.HelperBytes.symbol_bytes.
Definition texts:=[(addr,code);(helper,literals)]++CandidateAccess.texts Equations.Zip215.
Definition permissions bias e:=G.Permissions (BlockAccess.image_byte bias texts)
 (fun x=>Permissions.within (bias+helper) (Z.of_nat(length literals)) x || RegionAccess.in_regions (CandidateAccess.data e) x).

Lemma candidate bias e : forall n s t,G.run (CandidateAccess.permissions Equations.Zip215 bias e)
 (store_policy e) n s=Some t -> G.run (permissions bias e) (store_policy e) n s=Some t.
Proof.
 intro n;apply Permissions.run_weaken_permissions.
 - intros x F;change (BlockAccess.image_byte bias texts x=true);unfold texts,BlockAccess.image_byte;rewrite existsb_app;apply orb_true_iff;right;exact F.
 - intros x H;apply orb_true_iff;right;exact H.
Qed.
