(* A failed preparation branches to the scatter CALL. The caller writes a
   zero mask and passes pointers and capacity without loading any data. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.cursors.InstructionRoute
 sym.cursors.ScalarBytes sym.cursors.WordSemantics sym.regions.MemoryGeometry.
From Machine.core Require Instr State.
From Machine.core.theory Require Permissions BlockAccess BlockWalk.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
From Machine Require sym.cursors.FetchAccess.
From Ed25519Simd.Zip215 Require ScatterBytes.
From Ed25519Simd.VerifyBatch Require Import Return.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition permissions:=BlockAccess.text_only.
Definition arguments := Eval vm_compute in
 match BlockWalk.decode_block 5 [(0,Image.local_code)] 541 with Some ops=>ops|None=>[] end.
Definition call pc := arguments++[(5%nat,Instr.CALL (ScatterBytes.address-(pc+574)))].
Definition bound pc text := BlockWalk.decode_block 6 [(0,text)] 541=Some(call pc).

Theorem dispatch o pc dst text e s cf : Image.matches pc dst text -> bound pc text ->
 fits64 o (Z.of_nat(length text)) -> (forall x,o<=x<o+Z.of_nat(length text) -> ~writable e x) ->
 regs s 0%nat mod 2^32=0 ->
 FetchAccess.checked (permissions o text) (store_policy e) (writable e) o text 8 (State (Running 385) s cf).
Proof.
 intros Shape Code Fit Apart Zero.
 assert (NoRead:forall off n st c,BlockAccess.operands (permissions o text) (store_policy e) o text off n (fun _=>True) ->
   FetchAccess.checked (permissions o text) (store_policy e) (writable e) o text n (State (Running off) st c)).
 { intros * Data;eapply FetchAccess.checked_block;[intro x;symmetry;apply store_policy_spec|
    exact Fit|exact Apart| |exact Data|intros;exact I];intros j J;apply Permissions.within_spec;lia. }
 replace 8%nat with (2+6)%nat by reflexivity.
 apply FetchAccess.checked_append;[exact Apart| |].
 - apply NoRead;BlockAccess.decode_operands_from Image.local_code ltac:(destruct Shape as [<- _];reflexivity).
   intros;apply BlockAccess.without_reads;repeat constructor.
 - intros mid ws First.
   pose proof (test_zero_taken o text 385 2 6 false 148 0 s cf ltac:(lia)
     ltac:(destruct Shape as [<- _];repeat constructor;vm_compute;discriminate || reflexivity) Zero) as Guard.
   change (385+Z.of_nat 2+Z.of_nat 6+148) with 541 in Guard;rewrite Guard in First;injection First as <- <-.
   apply (NoRead 541 6%nat);exists (call pc);split;[exact Code|split;[reflexivity|]].
   intros;apply BlockAccess.without_reads;repeat constructor.
Qed.
