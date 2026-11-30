(* The experimental private entries share the schedule proof. *)
From Ed25519Simd.LadderStep Require Audit ScheduleProof.

Theorem assembled_deferred_ladder_step_correct : Audit.schedule_contract.
Proof. exact ScheduleProof.component_checks. Qed.
