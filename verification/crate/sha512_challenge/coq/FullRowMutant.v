(* Reversing the all-full branch takes the fast path on eight exhausted
   lanes. Its first scalar pointer load violates the loader's read set. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Program Permissions.
From Ed25519Simd.Sha512Challenge Require Import Audit.
From Ed25519Simd.Sha512Challenge Require Image RowDispatch MixedRows RowLoader CoreTail.
From Mutations Require Code Literals RowFixture.
Module Guard:=Machine.core.Access.
Local Open Scope Z_scope.

Definition start:=Z.of_nat(RowDispatch.pos Image.Rows).
Definition initial:=RowFixture.entry start.
Definition permissions:=RowDispatch.permissions Code.symbol_bytes 0 (RowLoader.readable initial).
Definition run n:=Guard.run permissions CoreTail.no_stores n initial.
Definition stop:=load 8 initial (reg initial RSP).

Lemma cannot_return n : option_map rip (run n)<>Some stop.
Proof.
 do 6 (destruct n as [|n];[vm_compute;discriminate|]).
 change (option_map rip (Guard.run permissions CoreTail.no_stores (6+n) initial)<>Some stop).
 assert (Blocked:run 6=None) by (vm_compute;reflexivity).
 unfold run in Blocked;rewrite run_add,Blocked;discriminate.
Qed.

Theorem rejected_by_loader_execution :
 ~component_facts Code.address Code.symbol_bytes Literals.address Literals.symbol_bytes.
Proof.
 intro C. assert (Fit:forall j,(j<8)%nat -> MixedRows.fits initial j).
 { intros j J;unfold MixedRows.fits;do 8 (destruct j;[split;[vm_compute;discriminate|intro H;change (1<=0) in H;lia]|]);lia. }
 destruct (row_loader_return _ _ _ _ C 0 initial (RowFixture.image_loaded start)
   ltac:(lia) ltac:(vm_compute;discriminate || reflexivity) eq_refl ltac:(vm_compute;discriminate)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;discriminate) Fit) as [n [out [Run [Back _]]]].
 apply (cannot_return n). change (run n=Some out) in Run;rewrite Run;exact (f_equal (@Some Z) Back).
Qed.
