(* The return slot of the decoder's internal calls, below its aligned frame. *)
From Coq Require Import ZArith Lia.
From Ed25519Simd.VerifyBatch Require Import Return BatchScalar.
From Ed25519Simd.VerifyBatch Require Rows.
From Ed25519Simd.VerifyBatch Require DecoderFrame.
Local Open Scope Z_scope.

Definition text:=DecoderFrame.code.
Definition base bias:=bias+DecoderFrame.origin.
Definition link_slot pol e:=DecoderFrame.top (common_top pol e-112)-8.
Lemma depth pol e : sp e-2048<=link_slot pol e<sp e-1000.
Proof. unfold link_slot,DecoderFrame.top;pose proof(Z.mod_pos_bound (common_top pol e-112-40) 64 ltac:(lia));
 unfold common_top,Rows.frame,sp in *;destruct pol;lia. Qed.
