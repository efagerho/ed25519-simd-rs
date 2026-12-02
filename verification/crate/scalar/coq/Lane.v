From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.assembly.Instructions sym.regions.WordBounds sym.regions.Dependencies.
From Ed25519Simd.Scalar Require Import Program ScalarABI.
Import ListNotations. Open Scope Z_scope.
From Machine Require Export sym.regions.Lane.
Definition lane_effect := Machine.sym.regions.Lane.lane_effect scalar_program.
Definition lane_effects := Machine.sym.regions.Lane.lane_effects scalar_program.
Lemma view_effects d j s es : lane_models d j s ->
 lane_models (effects scalar_program es d) j (lane_effects j es s).
Proof. apply (Machine.sym.regions.Lane.view_effects scalar_program). Qed.
Lemma lane_effects_words j es s : Forall effect_words es -> lane_words s -> lane_words (lane_effects j es s).
Proof. apply (Machine.sym.regions.Lane.lane_effects_words scalar_program). Qed.
