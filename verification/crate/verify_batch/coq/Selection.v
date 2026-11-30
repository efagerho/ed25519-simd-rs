From Machine Require Import sym.cursors.LinkedRun sym.masks.MaskTransfer.
From Ed25519Simd.VerifyBatch Require PowerWrites RootTest RootAccept.

Record trace:=Trace { test:RootTest.trace; selection:cursor; masks:MaskTransfer.bank }.
Definition incoming r:=PowerWrites.return_masks (RootTest.power r).
Definition observe pol bias e p bank:=bind (RootTest.observe pol bias e p bank) (fun r=>
 option_map (fun '(q,m)=>Trace r q m) (RootAccept.execute bias (RootTest.at_test r) (incoming r))).
Lemma observed_steps pol bias e p bank t : observe pol bias e p bank=Some t ->
 RootTest.observe pol bias e p bank=Some (test t) /\
 RootAccept.execute bias (RootTest.at_test(test t)) (incoming(test t))=Some(selection t,masks t).
Proof.
 unfold observe;destruct (RootTest.observe _ _ _ _ _) as [r|] eqn:R;[|discriminate];cbn [bind].
 destruct (RootAccept.execute _ _ _) as [[q k]|] eqn:A;intros [= <-];cbn;auto.
Qed.
