(* From single instructions to instruction fetch and to runs.

   The byte-level interpreter decodes with the core decoder, so wherever it
   fetches and executes an instruction of a symbol, the core machine takes
   one step from a related state to a related state. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace sym.regions.MemoryGeometry.
From Machine Require sym.cursors.ScalarBytes sym.cursors.ScalarWords sym.cursors.MappedFetch sym.cursors.LinkedRun.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics Program.
From Machine.core.theory Require Policy.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.cursors.ScalarSim sym.cursors.VectorSim sym.cursors.StepSim.
Import ListNotations.
Local Open Scope Z_scope.

(* The fifteen bytes the core fetches begin with the symbol's bytes. *)
Lemma window_text o text s carry ks c k :
  well_formed s -> related s carry ks c -> MappedFetch.mapped (LinkedCalls.mem s) o text ->
  rip c = o + Z.of_nat k ->
  exists rest, window c = firstn 15 (skipn k text) ++ rest.
Proof.
  intros W R M P. exists (skipn (length (firstn 15 (skipn k text))) (window c)).
  apply starts_with.
  - rewrite window_length, length_firstn. lia.
  - intros i I. rewrite length_firstn, length_skipn in I.
    rewrite window_nth by lia. rewrite nth_firstn.
    replace (i <? 15)%nat with true by (symmetry; apply Nat.ltb_lt; lia). rewrite nth_skipn.
    rewrite (rd_mem _ _ _ _ W R), P.
    replace (o + Z.of_nat k + Z.of_nat i) with (o + Z.of_nat (k + i)) by lia.
    apply M. lia.
Qed.

(* A legacy state at load address [o] and the core state that stands for it. *)
Record tied (o : Z) (st : L.state) (ks : nat -> nat -> bool) (c : state) : Prop := Tied {
  tied_state : related (L.cpu_state st) (L.cf st) ks c;
  tied_pc : rip c = w64 (at_loc o (L.loc st))
}.

Section WithPolicy.
Variable pol : policy.

Theorem fetch_sim_in_image o text st ks c t ws :
  fits64 o (Z.of_nat (length text)) ->
  MappedFetch.mapped (LinkedCalls.mem (L.cpu_state st)) o text ->
  well_formed (L.cpu_state st) -> tied o st ks c ->
  L.fetch o text st = Some (t, ws) ->
  confined (fun x=>writable pol x=true) ws ->
  o <= rip c < o + Z.of_nat (length text) /\
  exists c', step pol c = Some c' /\ tied o t ks c'.
Proof.
  intros [O1 O2] M W [R P] F Own. unfold L.fetch in F.
  destruct (L.loc st) as [off|ip] eqn:Loc; [|discriminate].
  destruct (off <? 0) eqn:Neg; [discriminate|]. apply Z.ltb_ge in Neg.
  unfold L.decode in F.
  destruct (decode (firstn 15 (skipn (Z.to_nat off) text))) as [[n i]|] eqn:CD; [|discriminate].
  destruct (L.lower i) as [op|] eqn:Low; [|discriminate]. cbn [option_map] in F.
  assert (K : (Z.to_nat off < length text)%nat).
  { destruct (Nat.lt_ge_cases (Z.to_nat off) (length text)) as [|Far]; [assumption|].
    rewrite skipn_all2 in CD by exact Far. discriminate. }
  cbn [at_loc] in P.
  assert (PC : rip c = o + Z.of_nat (Z.to_nat off)).
  { rewrite P, Z2Nat.id by exact Neg. apply w64_small. lia. }
  destruct (window_text o text _ _ _ _ _ W R M PC) as [rest Win].
  destruct (decode_sound _ _ _ CD) as [V _].
  destruct (lower_sim i op V Low o off n _ _ ks c t ws pol W R F Own) as [c' [E [R' P']]].
  split; [rewrite PC;lia|]. exists c'. split.
  - unfold step. rewrite Win, (decode_app _ rest _ CD), PC, Z2Nat.id by exact Neg.
    replace (o + off + Z.of_nat n) with (o + (off + Z.of_nat n)) by ring. exact E.
  - split; [exact R'|exact P'].
Qed.

Corollary fetch_sim o text st ks c t ws :
  fits64 o (Z.of_nat (length text)) ->
  MappedFetch.mapped (LinkedCalls.mem (L.cpu_state st)) o text ->
  well_formed (L.cpu_state st) -> tied o st ks c ->
  L.fetch o text st = Some (t, ws) ->
  confined (fun x=>writable pol x=true) ws ->
  exists c', step pol c = Some c' /\ tied o t ks c'.
Proof.
  intros Fit M W T F Own;exact (proj2 (fetch_sim_in_image _ _ _ _ _ _ _ Fit M W T F Own)).
Qed.

(* A run that fetches from live memory, as long as it leaves the code alone. *)
Variable allowed : Z -> Prop.
Hypothesis permits_region : forall x, allowed x -> writable pol x=true.

Local Lemma translate ws : confined allowed ws -> confined (fun x=>writable pol x=true) ws.
Proof.
 apply Forall_impl. intros w In x X;apply permits_region,In,X.
Qed.

Theorem run_sim_in_image o text n : forall st ks c t ws,
  fits64 o (Z.of_nat (length text)) ->
  (forall x, o <= x < o + Z.of_nat (length text) -> ~ allowed x) ->
  MappedFetch.run n (MappedFetch.fetch o (length text)) st = Some (t, ws) ->
  confined allowed ws ->
  MappedFetch.mapped (LinkedCalls.mem (L.cpu_state st)) o text ->
  well_formed (L.cpu_state st) -> tied o st ks c ->
  (forall k u, (k<n)%nat -> run open k c=Some u -> o<=rip u<o+Z.of_nat(length text)) /\
  exists c', run pol n c = Some c' /\ tied o t ks c'.
Proof.
  induction n as [|n IH]; intros st ks c t ws Fit Apart Run Safe M W T.
  - injection Run as <- <-. split;[intros;lia|]. exists c. split; [reflexivity|exact T].
  - cbn [MappedFetch.run] in Run.
    destruct (MappedFetch.fetch o (length text) st) as [[mid own]|] eqn:F; [|discriminate].
    destruct (MappedFetch.run n _ mid) as [[last tail]|] eqn:Rest; [|discriminate].
    injection Run as <- <-. apply Forall_app in Safe as [Own Tail].
    pose proof F as F'. unfold MappedFetch.fetch in F'.
    rewrite (MappedFetch.snapshot_mapped _ _ _ M) in F'.
    destruct (fetch_sim_in_image _ _ _ _ _ _ _ Fit M W T F' (translate _ Own)) as [Here [c1 [S1 T1]]].
    assert (M1 : MappedFetch.mapped (LinkedCalls.mem (L.cpu_state mid)) o text).
    { rewrite (LinkedRun.fetched_memory _ _ _ _ _ F).
      exact (MappedFetch.keep_image _ _ _ _ _ M Apart Own). }
    pose proof (ScalarWords.fetched_wf _ _ _ _ _ W F') as W1.
    destruct (IH _ _ _ _ _ Fit Apart Rest Tail M1 W1 T1) as [Inside [c' [Rn T']]].
    split.
    { intros [|k] u K Prefix;[injection Prefix as <-;exact Here|].
      cbn [run] in Prefix. rewrite (Policy.step_weaken pol open (fun _ _=>eq_refl) _ _ S1) in Prefix.
      exact (Inside k u ltac:(lia) Prefix). }
    exists c'. split; [cbn [run]; now rewrite S1|exact T'].
Qed.

Theorem run_sim o text n : forall st ks c t ws,
  fits64 o (Z.of_nat (length text)) ->
  (forall x, o <= x < o + Z.of_nat (length text) -> ~ allowed x) ->
  MappedFetch.run n (MappedFetch.fetch o (length text)) st = Some (t, ws) ->
  confined allowed ws ->
  MappedFetch.mapped (LinkedCalls.mem (L.cpu_state st)) o text ->
  well_formed (L.cpu_state st) -> tied o st ks c ->
  exists c', run pol n c = Some c' /\ tied o t ks c'.
Proof.
  intros st ks c t ws Fit Apart Run Safe Map W T.
  exact (proj2 (run_sim_in_image _ _ _ _ _ _ _ _ Fit Apart Run Safe Map W T)).
Qed.

(* The same for the cursors the component proofs compose. *)
Theorem segment_sim o text n p q ks c :
  fits64 o (Z.of_nat (length text)) ->
  (forall x, o <= x < o + Z.of_nat (length text) -> ~ allowed x) ->
  LinkedRun.segment o text n p = Some q ->
  (forall ws, LinkedRun.log q = LinkedRun.log p ++ ws -> confined allowed ws) ->
  MappedFetch.mapped (LinkedCalls.mem (LinkedRun.machine p)) o text ->
  well_formed (LinkedRun.machine p) ->
  related (LinkedRun.machine p) (LinkedRun.carry p) ks c -> rip c = w64 (LinkedRun.ip p) ->
  exists c', run pol n c = Some c' /\
    related (LinkedRun.machine q) (LinkedRun.carry q) ks c' /\ rip c' = w64 (LinkedRun.ip q).
Proof.
  intros Fit Apart Seg Safe M W R P. unfold LinkedRun.segment in Seg.
  destruct (MappedFetch.run n _ _) as [[t ws]|] eqn:Run; [|discriminate].
  injection Seg as <-. cbn [LinkedRun.finish LinkedRun.log] in Safe.
  specialize (Safe ws eq_refl).
  assert (T : tied o (L.State (L.Running (LinkedRun.ip p - o)) (LinkedRun.machine p) (LinkedRun.carry p)) ks c).
  { split; [exact R|]. cbn [at_loc L.loc]. rewrite P. f_equal. ring. }
  destruct (run_sim _ _ _ _ _ _ _ _ Fit Apart Run Safe M W T) as [c' [Rn [R' P']]].
  exists c'. split; [exact Rn|split; [exact R'|]].
  rewrite P'. cbn [LinkedRun.finish LinkedRun.ip]. unfold LinkedRun.absolute. now destruct (L.loc t).
Qed.

(* A run to the symbol's return takes some number of core steps. *)
Theorem returning_sim o text fuel p q ks c :
  fits64 o (Z.of_nat (length text)) ->
  (forall x, o <= x < o + Z.of_nat (length text) -> ~ allowed x) ->
  LinkedRun.returning o (length text) fuel p = Some q ->
  (forall ws, LinkedRun.log q = LinkedRun.log p ++ ws -> confined allowed ws) ->
  MappedFetch.mapped (LinkedCalls.mem (LinkedRun.machine p)) o text ->
  well_formed (LinkedRun.machine p) ->
  related (LinkedRun.machine p) (LinkedRun.carry p) ks c -> rip c = w64 (LinkedRun.ip p) ->
  exists n c', (n <= fuel)%nat /\ run pol n c = Some c' /\
    related (LinkedRun.machine q) (LinkedRun.carry q) ks c' /\ rip c' = w64 (LinkedRun.ip q).
Proof.
  intros Fit Apart Ret Safe M W R P. unfold LinkedRun.returning in Ret.
  destruct (LinkedRun.until_return fuel _ _) as [[t ws]|] eqn:Until; [|discriminate].
  injection Ret as <-. cbn [LinkedRun.finish LinkedRun.log] in Safe. specialize (Safe ws eq_refl).
  destruct (LinkedRun.returned_run _ _ _ _ _ _ Until) as [n [back [Bound [Run _]]]].
  assert (T : tied o (L.State (L.Running (LinkedRun.ip p - o)) (LinkedRun.machine p) (LinkedRun.carry p)) ks c).
  { split; [exact R|]. cbn [at_loc L.loc]. rewrite P. f_equal. ring. }
  destruct (run_sim _ _ _ _ _ _ _ _ Fit Apart Run Safe M W T) as [c' [Rn [R' P']]].
  exists n, c'. split; [exact Bound|split; [exact Rn|split; [exact R'|]]].
  rewrite P'. cbn [LinkedRun.finish LinkedRun.ip]. unfold LinkedRun.absolute. now destruct (L.loc t).
Qed.

(* The same for the unbounded small-step relation the public contract of
   the batch verifier uses for an empty batch. *)
Theorem steps_sim o text st ws t :
  MappedFetch.steps o (length text) st ws t ->
  fits64 o (Z.of_nat (length text)) ->
  (forall x, o <= x < o + Z.of_nat (length text) -> ~ allowed x) ->
  confined allowed ws ->
  MappedFetch.mapped (LinkedCalls.mem (L.cpu_state st)) o text ->
  well_formed (L.cpu_state st) ->
  forall ks c, tied o st ks c -> exists n c', run pol n c = Some c' /\ tied o t ks c'.
Proof.
  induction 1 as [s|s mid last own tail F Rest IH]; intros Fit Apart Safe M W ks c T.
  - exists 0%nat, c. split; [reflexivity|exact T].
  - apply Forall_app in Safe as [Own Tail].
    pose proof F as F'. unfold MappedFetch.fetch in F'.
    rewrite (MappedFetch.snapshot_mapped _ _ _ M) in F'.
    destruct (fetch_sim _ _ _ _ _ _ _ Fit M W T F' (translate _ Own)) as [c1 [S1 T1]].
    assert (M1 : MappedFetch.mapped (LinkedCalls.mem (L.cpu_state mid)) o text).
    { rewrite (LinkedRun.fetched_memory _ _ _ _ _ F).
      exact (MappedFetch.keep_image _ _ _ _ _ M Apart Own). }
    pose proof (ScalarWords.fetched_wf _ _ _ _ _ W F') as W1.
    destruct (IH Fit Apart Tail M1 W1 ks c1 T1) as [n [c' [Rn T']]].
    exists (S n), c'. split; [cbn [run]; now rewrite S1|exact T'].
Qed.

End WithPolicy.
