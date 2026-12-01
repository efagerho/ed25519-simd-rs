From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.WordSemantics sym.cursors.LinkedCalls sym.cursors.ScalarBytes
 sym.cursors.MappedFetch sym.cursors.StoreInstructions sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace.
Local Open Scope Z_scope.

(* Memory remains byte-valued independently of the caller's register file. *)
Lemma step_bytes o off n op s c t ws : byte_memory (mem s) ->
 step o off n op s c=Some(t,ws) -> byte_memory(mem(cpu_state t)).
Proof.
 intros B R;rewrite (step_memory _ _ _ _ _ _ _ _ R).
 revert R;rewrite step_interpret;forms op;try discriminate;
 try match goal with
 | |-context[option_map _ ?x]=>destruct x as [[]|]
 | |-context[if ?b then _ else _]=>destruct b end;
 cbn [option_map];intro R;try discriminate;injection R as _ <-;try exact B;
 (apply write_bytes_well_formed;[exact B|intros;first [apply word_byte_bound|apply Z.mod_pos_bound;lia]]).
Qed.

Lemma fetched_bytes o text s t ws : byte_memory(mem(cpu_state s)) ->
 ScalarBytes.fetch o text s=Some(t,ws) -> byte_memory(mem(cpu_state t)).
Proof.
 intro B;unfold ScalarBytes.fetch;destruct(loc s);try discriminate;destruct (_<?_);try discriminate.
 destruct(decode _) as [[n op]|];try discriminate;apply step_bytes,B.
Qed.
Theorem run_bytes n o len : forall s t ws,byte_memory(mem(cpu_state s)) ->
 run n (MappedFetch.fetch o len) s=Some(t,ws) -> byte_memory(mem(cpu_state t)).
Proof.
 induction n as [|n IH];intros s t ws B R;[injection R as <- <-;exact B|].
 cbn [run] in R;destruct(MappedFetch.fetch _ _ s) as [[u own]|] eqn:F;[|discriminate].
 destruct(run n _ u) as [[v tail]|] eqn:T;[|discriminate].
 injection R as <- _;exact (IH _ _ _ (fetched_bytes _ _ _ _ _ B F) T).
Qed.
