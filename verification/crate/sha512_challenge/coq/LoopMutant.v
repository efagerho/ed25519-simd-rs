(* Reversing the k5 branch makes an already finished batch attempt a CALL.
   The real return path has no permission to write its stack. *)
From Coq Require Import ZArith Lia.
From Machine.core Require Import State.
From Machine.core.theory Require Import Permissions.
From Ed25519Simd.Sha512Challenge Require Import Audit LoopControl.
From Mutations Require Code Literals RowFixture.
Module Guard := Machine.core.Access.
Local Open Scope Z_scope.

Definition initial := RowFixture.entry (Z.of_nat start).
Definition permissions := RowDispatch.permissions Code.symbol_bytes 0 (within (reg initial RBP) 16).
Lemma unexpected_call : Guard.run permissions CoreTail.no_stores 6 initial=None.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Guard.run.

Theorem rejected_by_loop_execution :
 ~component_facts Code.address Code.symbol_bytes Literals.address Literals.symbol_bytes.
Proof.
 intro C;destruct (block_control _ _ _ _ C) as [Exit _].
 destruct (Exit 0 initial (RowFixture.image_loaded _) ltac:(lia) ltac:(vm_compute;discriminate)
   eq_refl ltac:(vm_compute;discriminate) ltac:(intros j J;unfold kbit;now destruct (j<?64)%nat)) as [t [Run _]].
 change (Guard.run permissions CoreTail.no_stores 6 initial=Some t) in Run.
 rewrite unexpected_call in Run;discriminate.
Qed.
