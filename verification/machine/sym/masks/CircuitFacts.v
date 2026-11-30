From Coq Require Import List Bool Arith Lia ZArith.
From Machine Require Import sym.assembly.Instructions sym.masks.MaskTrace.
From Machine.sym Require CircuitFacts.
Include Machine.sym.CircuitFacts.
Import ListNotations. Local Open Scope nat_scope.

(* Every supported instruction with a ZMM destination from the common
   instruction set computes exactly its shared lane semantics. *)
Lemma lower_vector_correct read regs dst op e (v : arg -> Z) mem :
  (forall base disp a, read base disp = Some a -> v a = mem base disp) ->
  v (Lit 0) = 0%Z ->
  lower_vector read regs dst op = Some e ->
  match e with Existing a => v a | Compute g => denote v g end =
  bits mem (fun r => v (regs r)) dst op.
Proof.
  intros Load Zero. destruct op; cbn [lower_vector]; try discriminate;
    try (intros [= <-]; reflexivity).
  - destruct (read base disp) as [a|] eqn:E; [|discriminate].
    intros [= <-]. apply (Load _ _ _ E).
  - destruct (Nat.eqb_spec a b) as [->|N]; [|discriminate].
    intros [= <-]. cbn [bits]. now rewrite Z.lxor_nilpotent.
Qed.
