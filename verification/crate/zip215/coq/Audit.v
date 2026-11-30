From Coq Require Import List Bool ZArith Lia.
From Machine Require Import sym.regions.ByteMemory sym.masks.MaskTrace sym.masks.MaskPrograms.
From Ed25519 Require Equations.
From Ed25519Simd.Torsion Require Audit Program.
From Curve25519.group Require Import Affine Representation PrimeField.
From Ed25519Simd.PostHash Require Import Staging Product.
From Ed25519Simd.Zip215 Require Import ScatterLanes Caller Binding.
Import ListNotations. Local Open Scope Z_scope.
From Ed25519Simd.Zip215 Require ScatterTrace.
From Ed25519Simd.Zip215 Require ScatterBytes.

Definition torsion_run pad q r init := result (program_tree 1500 1032 20 Ed25519Simd.Torsion.Program.code pad)
 (Torsion.Audit.inputs q r) init.

(* The paired decoder supplies R in affine extended coordinates. *)
Definition input_R raw valid j r :=
 if Z.testbit valid (Z.of_nat j) then exists R,
 PointEncoding.decodes raw R /\ represents_point true r R /\
 residue (Edwards.cz r)=1%fp /\ forall P,PointEncoding.decodes raw P -> P=R
 else forall R,~PointEncoding.decodes raw R.

Definition direct_correct := forall q r Q raw valid meta len out pad init,
 (pad<4)%nat -> positions meta len -> Torsion.Audit.input_bounds q r ->
 (forall j,(j<8)%nat -> represents_point true (Wide51.point_values q j)(Q j) /\
  input_R (raw j) valid j (Wide51.point_values r j)) ->
 exists m final, torsion_run pad q r init=Some m /\
 scatter meta len (Z.land m valid) out=Some final /\
 exists verdict, (forall j,(j<8)%nat -> (verdict j=true <-> Equations.zip215_R (raw j)(Q j))) /\
 final=place (active meta) 0 meta verdict out.

Record zip215_contract : Prop := {
 caller_image : linked_image;
  scatter_writes : ScatterTrace.confined_prefix ScatterBytes.symbol_bytes;
 staged_calls : candidate_abi /\ exit_of DecodedCheck=Jump Always false (Entry Scatter);
 candidate_result : product_correct true;
 decoded_result : direct_correct
}.
