(* The traces of routines assembled from parts: a program laid out alone at
   address zero, or a main program and a helper linked at their addresses,
   with calls, jumps and RIP-relative literals free to cross between them.
   [WalkSound] proves their results sound for the core machine. *)
From Coq Require Import List ZArith.
From Machine Require sym.masks.MaskTrace.
From Machine.sym Require Walk.
Import ListNotations.
Local Open Scope Z_scope.

Definition program_writes fuel depth rows (p : list MaskTrace.part) pad :=
  Walk.routine fuel depth (fun _ => rows) pad [(0, MaskTrace.bytes p)] 0.

Definition program_tree fuel depth rows p pad :=
  MaskTrace.erase_writes (program_writes fuel depth rows p pad).

Definition linked_writes fuel depth rows pad start (code : list MaskTrace.part) other helper :=
  Walk.routine fuel depth rows pad [(start, MaskTrace.bytes code); (other, MaskTrace.bytes helper)] start.

(* The definitions as equations, so a proof can rewrite between them instead
   of asking the kernel to compare a trace computation with its definition. *)
Lemma program_writes_routine fuel depth rows p pad :
  program_writes fuel depth rows p pad = Walk.routine fuel depth (fun _ => rows) pad [(0, MaskTrace.bytes p)] 0.
Proof. reflexivity. Qed.

Lemma program_tree_writes fuel depth rows p pad :
  program_tree fuel depth rows p pad = MaskTrace.erase_writes (program_writes fuel depth rows p pad).
Proof. reflexivity. Qed.

Lemma linked_writes_routine fuel depth rows pad start code other helper :
  linked_writes fuel depth rows pad start code other helper =
  Walk.routine fuel depth rows pad [(start, MaskTrace.bytes code); (other, MaskTrace.bytes helper)] start.
Proof. reflexivity. Qed.
