(* The lowering of a vector instruction to a circuit gate computes the same
   lane as the lane evaluator. Re-exports the circuit facts for its users. *)
From Coq Require Import List Bool Arith Lia ZArith.
From Machine Require Import sym.assembly.Instructions sym.masks.MaskTrace.
From Machine.sym Require CircuitFacts.
Include Machine.sym.CircuitFacts.
Import ListNotations. Local Open Scope nat_scope.

(* Every supported instruction with a ZMM destination from the common
   instruction set computes exactly its shared lane semantics. *)
Lemma lower_vector_correct read regs i e (v : arg -> Z) mem :
  (forall base disp a, read base disp = Some a -> v a = mem base disp) ->
  v (Lit 0) = 0%Z ->
  lower_vector read regs i = Some e ->
  match e with Existing a => v a | Compute g => denote v g end =
  bits mem (fun r => v (regs r)) i.
Proof.
  intros Load Zero. destruct i; cbn [lower_vector]; try discriminate.
  - destruct b as [b|m|m]; [|discriminate..]. destruct op; try discriminate;
      try (intros [= <-]; reflexivity).
    destruct (Nat.eqb_spec a b) as [->|N]; [|discriminate].
    intros [= <-]. cbn [bits Step.vbin_lane operand_bits]. now rewrite Z.lxor_nilpotent.
  - destruct to_left; intros [= <-]; reflexivity.
  - destruct src as [a|[g [ix|] d|rel]|m]; try discriminate; [intros [= <-]; reflexivity|].
    cbn [bits operand_bits]. destruct (read _ _) as [a|] eqn:E; [|discriminate].
    intros [= <-]. apply (Load _ _ _ E).
Qed.
