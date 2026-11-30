From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun.
From Ed25519Simd.VerifyBatch Require Import DecodedRows.
From Ed25519Simd.VerifyBatch Require RootTest KeyReturn.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Theorem checked pol bias e t : KeyReturn.post pol bias e t ->
 geometry false e (buffer false e (machine(KeyReturn.returned t))).
Proof.
 intro K;pose proof(KeyReturn.test_result _ _ _ _ K) as T.
 pose proof(RootTest.power_result _ _ _ _ T) as [Stages _].
 eapply finish_geometry;[exact (RootTest.finish_arguments _ _ _ _ T)|exact (KeyReturn.finish_result _ _ _ _ K)|
   exact (proj1(proj1(proj1 Stages)))|exact (RootTest.initial_operands _ _ _ _ T false)|exact (RootTest.setup_fields_live _ _ _ _ T false)].
Qed.
End Iteration.
