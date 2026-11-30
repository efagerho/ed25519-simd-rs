(* The experimental ladder uses the private-entry schedule certificate. *)
From Ed25519Simd.FullLadder Require ScheduleProof.

Theorem assembled_deferred_full_ladder_correct : ScheduleProof.schedule_contract.
Proof. exact ScheduleProof.component_checks. Qed.
