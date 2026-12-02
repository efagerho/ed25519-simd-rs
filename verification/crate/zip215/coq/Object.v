From Coq Require Import List Bool ZArith Lia.
From Machine Require Import sym.regions.ByteMemory.
From Curve25519.group Require Import PrimeField Affine Representation.
From Ed25519Simd.Torsion Require Audit Object.
From Ed25519Simd.PostHash Require Import Staging Product.
From Ed25519Simd.Zip215 Require Import ScatterLanes Caller Binding Audit.
From Ed25519 Require Equations.
From Ed25519Simd.Zip215 Require ScatterCore.
Import ListNotations. Local Open Scope Z_scope.

Lemma image_ok : linked_image.
Proof.
 split.
 - intros s H; destruct s; try (simpl in H;intuition discriminate); vm_compute;split;reflexivity.
 - vm_compute;split;reflexivity.
Qed.

Lemma direct_ok : direct_correct.
Proof.
 intros q r Q raw meta len out pad init P M Bound Inputs.
 destruct (Torsion.Audit.run_correct Torsion.Object.component_checks _ _ _ init P Bound)
   as [m [Run [_ Bits]]].
 exists m;split;[exact Run|];split;[apply scatter_lanes;auto|].
 intros j J On;destruct (Inputs j J On) as [Qrep [R [Enc [Rep Affine]]]].
 rewrite (proj2 (Bits j J) (Q j) R Qrep Rep Affine);split.
 - intro H;exists R;auto.
 - intros [A [E H]];now rewrite (PointEncoding.decodes_unique _ _ _ E Enc) in H.
Qed.

Theorem assembled_zip215_correct : zip215_contract.
Proof.
 constructor;[exact image_ok|exact ScatterCore.returned|split;[apply candidate_abi_ok|reflexivity]|apply product_ok|exact direct_ok].
Qed.
