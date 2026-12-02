From Coq Require Import List ZArith Lia.
From Machine.core Require State.
From Ed25519Simd.VerifyBatch Require Import Policy Return BatchScalar.
From Ed25519Simd.VerifyBatch Require BatchWindow IndexStores WrapperInputs Rows EligibleLanes.
Local Open Scope Z_scope.

(* The decoder segment writes the staged copies, both points, its private
   stack and the eligibility byte. The caller's frame facts survive it. *)
Section Iteration.
Context `{iteration:BatchWindow.t}.
Record context pol bias outer e (q:State.state):Prop:=Context {
 links:return_slots pol bias outer e (State.byte q);
 outputs:saved_outputs pol e (State.byte q);
 metadata:BatchWindow.metadata e (State.byte q);
 caller:BatchWindow.saved_caller e q;
 inputs:WrapperInputs.layout e (State.byte q)
}.

Theorem restore pol bias outer e c u : placement e -> context pol bias outer e c ->
 EligibleLanes.post pol bias e c u -> context pol bias outer e u.
Proof.
 intros P [Links Outputs Meta [Saved BP] Layout] Post.
 destruct P as [[[S0 S1] _] [[C0 C1] _] _ Dis _ _];unfold ByteRanges.disjoint in Dis.
 assert (CT:common_top pol e=sp e-1008) by (unfold common_top,Rows.frame,sp;destruct pol;ring).
 assert (FR:Rows.frame e=sp e-1000) by reflexivity.
 assert (Same:forall x,(common_top pol e-104<=x<sp e+8 \/ BatchWindow.external_byte e x) -> x<>Rows.frame e+840 ->
   State.byte u x=State.byte c x).
 { intros x X N;apply (EligibleLanes.kept _ _ _ _ _ Post);unfold EligibleLanes.touched,BatchWindow.external_byte,span in *;lia. }
 constructor.
 - eapply slots_preserved;[|exact Links];intros x X;apply Same;lia.
 - eapply keep_saved_outputs;[|exact Outputs];intros x X;apply Same;lia.
 - eapply IndexStores.metadata_preserved;[|exact Meta];intros x X;apply Same;lia.
 - split.
   + intros x X;change (State.byte u x=BatchWindow.expected e x);rewrite Same;[apply Saved,X| |];
     pose proof (BatchWindow.geometry _ _ X);unfold BatchWindow.external_byte in *;lia.
   + change (State.reg u State.RBP=State.reg e State.RBP);rewrite (EligibleLanes.kept_rbp _ _ _ _ _ Post);exact BP.
 - eapply WrapperInputs.preserve;[|exact Layout];intros x X;apply Same;unfold WrapperInputs.needed,span in X;lia.
Qed.
End Iteration.
