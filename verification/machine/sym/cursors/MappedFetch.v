From Machine.sym Require Trace.
From Coq Require Import List ZArith Lia.
From Machine.core Require State.
From Machine Require Import sym.cursors.ScalarBytes sym.cursors.LinkedCalls core.theory.WriteTrace.
Import ListNotations. Local Open Scope Z_scope.

(* Fetch from the current data memory, so a store into the symbol changes
   the next decode. The symbol extent only bounds the instruction slice. *)
Fixpoint snapshot (m:Z->Z) a size := match size with
 | O=>[] | S n=>m a::snapshot m (a+1) n end.
Definition mapped := State.bytes_at.
Lemma snapshot_nth m : forall n a i, (i < n)%nat ->
  nth i (snapshot m a n) 0 = m (a + Z.of_nat i).
Proof.
  induction n as [|n IH]; intros a i I; [lia|]. cbn [snapshot].
  destruct i as [|i]; cbn [nth]; [now rewrite Z.add_0_r|].
  rewrite IH by lia. f_equal. lia.
Qed.

Lemma snapshot_is_mapped m a bytes : snapshot m a (length bytes)=bytes -> mapped m a bytes.
Proof. intros Snap i I;now rewrite <- (snapshot_nth m _ a i I),Snap. Qed.

Lemma snapshot_mapped text : forall m a, mapped m a text -> snapshot m a (length text)=text.
Proof.
 induction text as [|b text IH];intros m a M;[reflexivity|].
 cbn [length snapshot]. f_equal.
 - specialize (M 0%nat ltac:(cbn;lia)). now rewrite Z.add_0_r in M.
 - apply IH;intros i I;specialize (M (S i) ltac:(cbn;lia)).
   cbn [nth] in M;rewrite Nat2Z.inj_succ in M.
   replace (a+1+Z.of_nat i) with (a+Z.succ (Z.of_nat i)) by lia;exact M.
Qed.

Definition fetch o size s := ScalarBytes.fetch o (snapshot (mem(cpu_state s)) o size) s.
Definition steps o size := Trace.steps (fetch o size).

Lemma keep_image o text allowed m ws : mapped m o text ->
 (forall x,o<=x<o+Z.of_nat(length text) -> ~allowed x) ->
 confined allowed ws -> mapped (replay m ws) o text.
Proof.
 intros M Outside Safe i I;rewrite frame with (region:=allowed) by (auto;apply Outside;lia);apply M,I.
Qed.

(* The invariant is about actual executed instructions. No writable-region
   check participates in fetch, decode or execution. *)
Section Simulation.
Variables (o:Z) (text:list Z) (inv:state->Prop) (allowed:Z->Prop).
Hypothesis separate : forall x,o<=x<o+Z.of_nat(length text) -> ~allowed x.
Hypothesis safe_step : forall s t ws,inv s -> ScalarBytes.fetch o text s=Some(t,ws) ->
 confined allowed ws /\ inv t.

Lemma next_image s t ws : mapped (mem(cpu_state s)) o text ->
 ScalarBytes.fetch o text s=Some(t,ws) -> confined allowed ws ->
 mapped (mem(cpu_state t)) o text.
Proof.
 intros M F W. assert (Run:ScalarBytes.steps o text s ws t).
 { replace ws with (ws++[]) by apply app_nil_r;eapply Trace.advance;[exact F|constructor]. }
 rewrite (steps_memory _ _ _ _ _ Run);apply keep_image with (allowed:=allowed);assumption.
Qed.

Lemma to_linked s ws t : steps o (length text) s ws t -> inv s ->
 mapped (mem(cpu_state s)) o text -> ScalarBytes.steps o text s ws t.
Proof.
 induction 1 as [s|s mid last ws tail F T IH];intros I M;[constructor|].
 unfold fetch in F;rewrite (snapshot_mapped _ _ _ M) in F.
 destruct (safe_step _ _ _ I F) as [W J].
 eapply Trace.advance;[exact F|apply IH;[exact J|eapply next_image;eauto]].
Qed.

Lemma from_linked s ws t : ScalarBytes.steps o text s ws t -> inv s ->
 mapped (mem(cpu_state s)) o text -> steps o (length text) s ws t.
Proof.
 induction 1 as [s|s mid last ws tail F T IH];intros I M;[constructor|].
 destruct (safe_step _ _ _ I F) as [W J].
 eapply Trace.advance;[unfold fetch;rewrite (snapshot_mapped _ _ _ M);exact F|
 apply IH;[exact J|eapply next_image;eauto]].
Qed.
End Simulation.

Theorem same_prefixes o text s (allowed:Z->Prop) :
 mapped (mem(cpu_state s)) o text ->
 (forall x,o<=x<o+Z.of_nat(length text) -> ~allowed x) ->
 (forall ws last,ScalarBytes.steps o text s ws last -> confined allowed ws) ->
 forall ws last, steps o (length text) s ws last <-> ScalarBytes.steps o text s ws last.
Proof.
 intros M Apart All. set (reachable:=fun t=>exists xs,ScalarBytes.steps o text s xs t).
 assert (Init:reachable s) by (exists [];constructor).
 assert (Next:forall a b writes,reachable a -> ScalarBytes.fetch o text a=Some(b,writes) ->
          confined allowed writes /\ reachable b).
 { intros a b writes [xs P] F.
   assert (One:ScalarBytes.steps o text a writes b).
   { replace writes with (writes++[]) by apply app_nil_r.
     eapply Trace.advance;[exact F|constructor]. }
   pose proof(Trace.append _ _ _ _ P _ _ One) as R.
   split;[pose proof (All _ _ R) as W;apply Forall_app in W as [_ W];exact W|exists (xs++writes);exact R]. }
 intros ws last;split;intro R.
 - exact (to_linked _ _ _ _ Apart Next _ _ _ R Init M).
 - exact (from_linked _ _ _ _ Apart Next _ _ _ R Init M).
Qed.

(* Execute exactly n instructions. Encountering an undecodable instruction
   before n steps is an error, including after an early return. *)
Definition tick := state -> option (state*list store).
Notation run := (@Trace.run ScalarBytes.state WriteTrace.store) (only parsing).
Notation run_prefix := (@Trace.run_prefix ScalarBytes.state WriteTrace.store) (only parsing).
Notation run_split := (@Trace.run_split ScalarBytes.state WriteTrace.store) (only parsing).
Notation run_append := (@Trace.run_append ScalarBytes.state WriteTrace.store) (only parsing).
Lemma run_lift o text (allowed:Z->Prop) n : forall s t ws,
 run n (ScalarBytes.fetch o text) s=Some(t,ws) -> confined allowed ws ->
 mapped (mem(cpu_state s)) o text ->
 (forall x,o<=x<o+Z.of_nat(length text) -> ~allowed x) ->
 run n (fetch o (length text)) s=Some(t,ws).
Proof.
 induction n as [|n IH];intros s t ws F W M Const;[exact F|].
 cbn [run] in F|-*. destruct (ScalarBytes.fetch o text s) as [[mid own]|] eqn:E;try discriminate.
 destruct (run n _ mid) as [[last rest]|] eqn:R;try discriminate;injection F as <- <-.
 apply Forall_app in W as [Head Tail]. unfold fetch at 1;rewrite (snapshot_mapped _ _ _ M),E.
 rewrite (IH _ _ _ R Tail);[reflexivity| |exact Const].
 exact (next_image _ _ _ Const _ _ _ M E Head).
Qed.

Lemma run_steps n o text : forall s t ws,run n (ScalarBytes.fetch o text) s=Some(t,ws) ->
 ScalarBytes.steps o text s ws t.
Proof. apply Trace.run_steps. Qed.
