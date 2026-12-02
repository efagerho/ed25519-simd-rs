(* The window's descriptor rows and which lanes SHA-512 and the scorer serve. *)
From Coq Require Import List ZArith Lia Bool.
From Ed25519Simd.VerifyBatch Require Import Policy Return Audit.
From Ed25519Simd.VerifyBatch Require BatchWindow EligibleLanes RootDecision BatchDecode ScalarReject.
Local Open Scope Z_scope.

Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition row e j:=read_input (State.byte e) (State.reg e State.RDI) (BatchWindow.row e j).
Definition eligible pol e j:=Optimized.eligible_input pol (row e j).
Definition active pol e:=exists j,(j<8)%nat /\ eligible pol e j.
Definition selection pol e on:=forall j,(j<8)%nat -> (on j=true <-> eligible pol e j).

Lemma candidate e j : EligibleLanes.candidate e j <-> eligible Zip215 e j.
Proof.
 unfold EligibleLanes.candidate,eligible,Optimized.eligible_input;rewrite !RootDecision.signed_encoding.
 unfold BatchDecode.original_encoding,ScalarReject.original_scalar,row;unfold Equations.eligible;tauto.
Qed.
Lemma candidate_of pol e j : eligible pol e j -> EligibleLanes.candidate e j.
Proof. rewrite candidate;destruct pol;trivial. Qed.
End Iteration.
