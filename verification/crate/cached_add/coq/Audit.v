From Coq Require Import List ZArith.
From Machine Require Import sym.assembly.ProgramLayout sym.regions.FlatMemory.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Program.
From Machine Require Import sym.regions.RegionCore.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.CachedAdd Require Import Program CachedAddABI CachedAddMemory CachedAddSpec.
Import ListNotations. Local Open Scope Z_scope.

Definition operand loc affine := cons (origin loc cached,cache_length affine) nil.
Definition call raw := forall full affine s, loaded s (rip s) raw ->
  valid_placement affine (location s (reg s RSI)) (Z.of_nat (length raw)) (pad s) ->
  reg s RDX = flag_word full -> reg s RCX = flag_word affine ->
  let loc:=location s (reg s RSI) in
  checked_routine (PointCore.permissions loc (pad s) raw (operand loc affine)) (policy loc (pad s)) s
    (fun t => cached_add_spec full affine (words s (reg s RDI)) (words s (reg s RSI)) (words t (reg s RDI))).

Record cached_add_contract (symbol_bytes : list Z) : Prop := {
 code_matches : image add_cached_program = symbol_bytes;
 core_return : call symbol_bytes
}.
Arguments code_matches {symbol_bytes} _.
