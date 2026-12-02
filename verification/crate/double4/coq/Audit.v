From Coq Require Import List ZArith.
From Machine Require Import sym.assembly.ProgramLayout sym.regions.FlatMemory.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Program.
From Machine Require Import sym.regions.RegionCore.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.Double4 Require Import Program Double4ABI Double4Memory Double4Spec.
Import ListNotations. Local Open Scope Z_scope.

Definition call raw := forall s, loaded s (rip s) raw ->
  point_placement (location s 0) (Z.of_nat (length raw)) (pad s) ->
  checked_routine (PointCore.permissions (location s 0) (pad s) raw nil) (policy (location s 0) (pad s)) s
    (fun t => double4_spec (words s (reg s RDI)) (words t (reg s RDI))).

Record double4_contract (symbol_bytes : list Z) : Prop := {
 code_matches : image double4_program = symbol_bytes;
 core_return : call symbol_bytes
}.
Arguments code_matches {symbol_bytes} _.
