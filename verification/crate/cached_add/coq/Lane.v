From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.assembly.Instructions sym.regions.WordBounds sym.regions.Dependencies.
From Curve25519 Require Import Field Radix51.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.CachedAdd Require Import Program CachedAddABI.
Import ListNotations. Open Scope Z_scope.
From Machine Require Export sym.regions.Lane.
Definition lane_effect := Machine.sym.regions.Lane.lane_effect add_cached_program.
Definition lane_effects := Machine.sym.regions.Lane.lane_effects add_cached_program.
Lemma view_effects d j s es : lane_models d j s ->
 lane_models (effects add_cached_program es d) j (lane_effects j es s).
Proof. apply (Machine.sym.regions.Lane.view_effects add_cached_program). Qed.
Lemma lane_effects_words j es s : Forall effect_words es -> lane_words s -> lane_words (lane_effects j es s).
Proof. apply (Machine.sym.regions.Lane.lane_effects_words add_cached_program). Qed.
Definition field s region coord := fun i=>cells s(region,64*Z.of_nat(coord+i)).
Definition rfield s reg := fun i=>registers s(reg+i)%nat.
