From Coq Require Import List Bool ZArith Lia.
From Machine Require Import sym.regions.ByteMemory.
From Curve25519.group Require Import PrimeField Affine Representation.
From Ed25519Simd.Torsion Require Audit Object.
From Ed25519Simd.PostHash Require Import Staging Product.
From Ed25519Simd.Zip215 Require Import ScatterLanes Caller Binding Audit.
From Ed25519 Require Equations.
From Ed25519Simd.Zip215 Require ScatterTrace.
Import ListNotations. Local Open Scope Z_scope.

Lemma image_ok : linked_image.
Proof.
 split.
 - intros s H; destruct s; try (simpl in H;intuition discriminate); vm_compute;split;reflexivity.
 - vm_compute;split;reflexivity.
Qed.

Lemma direct_ok : direct_correct.
Proof.
 intros q r Q raw valid meta len out pad init P M Bound Inputs.
 destruct(Torsion.Audit.run_correct Torsion.Object.component_checks _ _ _ init P Bound)
 as [m [Run [_ Bits]]]. set (v:=fun j=>Z.testbit (Z.land m valid)(Z.of_nat j)).
 exists m,(place (active meta) 0 meta v out);split;[exact Run|]. split.
 - apply scatter_lanes;auto.
 - exists v;split;[|reflexivity]. intros j J;destruct(Inputs j J) as [Qrep R].
   unfold v,input_R in *. rewrite Z.land_spec. destruct (Z.testbit valid (Z.of_nat j)).
   + destruct R as [Pnt [Enc [Rep [Affine Unique]]]]. rewrite Bool.andb_true_r.
     rewrite (proj2(Bits j J) (Q j) Pnt Qrep Rep Affine). split.
     * intro H;exists Pnt;auto.
     * intros [A [E H]];now rewrite (Unique A E) in H.
   + rewrite Bool.andb_false_r;split;[discriminate|]. intros [A [E _]];contradiction (R A).
Qed.

Theorem assembled_zip215_correct : zip215_contract.
Proof.
 constructor;[exact image_ok|exact ScatterTrace.scatter_confined|split;[apply candidate_abi_ok|reflexivity]|apply product_ok|exact direct_ok].
Qed.
