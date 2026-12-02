(* The experimental ladder with deferred carries, on the core machine.
   Compiled as FullLadder.Object. *)
From Ed25519Simd.StageRound Require Audit Object.
From Ed25519Simd.LadderStep Require Object.
From Ed25519Simd.FullLadder Require Import Audit.
From Ed25519Simd.FullLadder Require NativeLadder.

Theorem assembled_deferred_full_ladder_correct : full_ladder_contract.
Proof.
 intros slide c full B A PC Texts P Mode Fits Digits Tables.
 exact (NativeLadder.call slide c full B A
   (Ed25519Simd.StageRound.Audit.core_return _ Ed25519Simd.StageRound.Object.assembled_stage_round_correct)
   Ed25519Simd.LadderStep.Object.assembled_deferred_ladder_step_correct PC Texts P Mode Fits Digits Tables).
Qed.
