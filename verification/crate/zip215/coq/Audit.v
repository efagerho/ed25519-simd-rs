From Coq Require Import List Bool ZArith Lia.
From Machine Require Import sym.regions.ByteMemory sym.masks.MaskTrace sym.masks.MaskPrograms.
From Ed25519 Require Equations.
From Ed25519Simd.Torsion Require Audit Program.
From Curve25519.group Require Import Affine Representation PrimeField.
From Ed25519Simd.PostHash Require Import Staging Product.
From Ed25519Simd.Zip215 Require Import ScatterLanes Caller Binding.
Import ListNotations. Local Open Scope Z_scope.
From Ed25519Simd.Zip215 Require ScatterCore.
From Ed25519Simd.Zip215 Require ScatterBytes.

Definition torsion_run pad q r init := result (program_tree 1500 1032 20 Ed25519Simd.Torsion.Program.code pad)
 (Torsion.Audit.inputs q r) init.

(* The paired decoder supplies R in affine extended coordinates. *)
Definition direct_correct := forall q r Q raw meta len out pad init,
 (pad<4)%nat -> positions meta len -> Torsion.Audit.input_bounds q r ->
 (forall j,(j<8)%nat -> eligible meta j=true ->
  represents_point true (Wide51.point_values q j)(Q j) /\
  exists R, PointEncoding.decodes (raw j) R /\
    represents_point true (Wide51.point_values r j) R /\
    residue (Edwards.cz (Wide51.point_values r j))=1%fp) ->
 exists m, torsion_run pad q r init=Some m /\
   let verdict:=fun j=>Z.testbit m (Z.of_nat j) in
   scatter meta len m out=Some (place (active meta) 0 meta verdict out) /\
   forall j,(j<8)%nat -> eligible meta j=true ->
     (verdict j=true <-> Equations.zip215_R (raw j)(Q j)).

Record zip215_contract : Prop := {
 caller_image : linked_image;
  scatter_returns : ScatterCore.returns ScatterBytes.symbol_bytes;
 staged_calls : candidate_abi /\ exit_of DecodedCheck=Jump Always false (Entry Scatter);
 candidate_result : product_correct true;
 decoded_result : direct_correct
}.
