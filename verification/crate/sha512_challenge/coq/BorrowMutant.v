(* Reverse JB after subtracting the offset. An exhausted row then attempts
   to read its pointer. Under the public row permissions that step fails. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Program Permissions.
From Ed25519Simd.Sha512Challenge Require Import Audit.
From Ed25519Simd.Sha512Challenge Require RowDispatch CoreTail Image.
From Mutations Require Code Literals RowFixture.
Module Guard:=Machine.core.Access.
Local Open Scope Z_scope.

Definition start := Z.of_nat(RowDispatch.pos(Image.TailRow 0)).
Definition stop := w64(Z.of_nat(RowDispatch.pos(Image.Loaded 0))).
Definition initial := RowFixture.entry start.
Definition read := RowDispatch.reads initial 0.
Definition permissions := RowDispatch.permissions Code.symbol_bytes 0 read.
Definition run n := Guard.run permissions CoreTail.no_stores n initial.

Lemma cannot_resume n : option_map rip (run n)<>Some stop.
Proof.
 do 4 (destruct n as [|n];[vm_compute;discriminate|]).
 change (option_map rip (Guard.run permissions CoreTail.no_stores (4+n) initial)<>Some stop).
 assert (Blocked:run 4=None) by (vm_compute;reflexivity).
 unfold run in Blocked;rewrite run_add,Blocked;discriminate.
Qed.

Theorem rejected_by_row_execution :
 ~component_facts Code.address Code.symbol_bytes Literals.address Literals.symbol_bytes.
Proof.
 intro C. destruct (message_rows _ _ _ _ C 0 0%nat initial ltac:(lia) (RowFixture.image_loaded start) ltac:(lia)
   ltac:(vm_compute;discriminate || reflexivity) ltac:(reflexivity) ltac:(vm_compute;discriminate || reflexivity)
   ltac:(intros Bad;change (1<=0) in Bad;lia)
   ltac:(intros i I;do 64 (destruct i;[reflexivity|]);lia)) as [n [out [R [PC _]]]].
 apply (cannot_resume n). change (run n=Some out) in R. rewrite R. exact (f_equal (@Some Z) PC).
Qed.
