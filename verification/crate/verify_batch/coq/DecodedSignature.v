From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun.
From Ed25519Simd.VerifyBatch Require Import Return DecodedRows.
From Ed25519Simd.VerifyBatch Require SignatureDecision PairReturn.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Theorem checked pol bias e t : placement e -> PairReturn.post pol bias e t ->
 geometry true e (buffer true e (machine(PairReturn.returned t))).
Proof.
 intros P Pair;set (f:=PairReturn.signature t);set (s:=PairReturn.sig_entry t).
 pose proof(PairReturn.signature_entry _ _ _ _ Pair) as Entry;fold s in Entry.
 pose proof(PairReturn.signature_result _ _ _ _ Pair) as Done;fold s f in Done.
 destruct(SignatureDecision.inputs _ _ _ _ P Pair) as [sq [Square [Operands Fields]]];fold f s in Operands,Fields.
 exact (finish_geometry true pol bias e sq s f Entry Done Square Operands Fields).
Qed.
End Iteration.
