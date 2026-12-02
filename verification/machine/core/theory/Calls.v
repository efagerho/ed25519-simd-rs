(* Compose a decoded direct CALL, a callee's proved execution under its
   private store policy, and code fetched at the return address. *)
From Coq Require Import ZArith List Lia.
From Machine.core Require Import Bits State Instr Decode Step.
From Machine.core.theory Require Import Basics Policy Reads Memory Program BlockWalk.
Local Open Scope Z_scope.

Definition slot s := w64 (reg s RSP - 8).
Definition enter s next target :=
  let a := slot s in
  with_pc (set_reg (with_mem s (write_mem (mem s) a 8 (byte_of next))) RSP a) target.

Lemma direct pol s next rel : step pol s = exec pol (CALL rel) next s ->
  permitted pol (slot s) 8 = true -> step pol s = Some (enter s next (next+rel)).
Proof. intros -> P. unfold exec, store, slot in *. now rewrite P. Qed.

Lemma stack_word s next target : load 8 (enter s next target) (slot s) = w64 next.
Proof.
  unfold enter. rewrite load_with_pc,load_set_reg.
  apply (load_store8 State.open s). unfold store. now rewrite permitted_open.
Qed.

Lemma stack_pointer s next target : reg (enter s next target) RSP = slot s.
Proof. unfold enter. rewrite reg_with_pc,reg_set_reg. apply w64_idem. Qed.

Lemma argument s next target r : r <> RSP -> reg (enter s next target) r = reg s r.
Proof. intro H. destruct r;reflexivity || contradiction. Qed.

(* Results witnessed by both phases refer to the very same returned state. *)
Theorem resume outer inner s child n back m final :
  includes outer inner -> step outer s = Some child ->
  run inner n child = Some back -> run outer m back = Some final ->
  run outer (S (n+m)) s = Some final.
Proof.
  intros Sub Call Body Tail. cbn [run]. rewrite Call.
  eapply Policy.run_append; [exact (run_weaken _ _ Sub _ _ _ Body)|exact Tail].
Qed.
