(* Opmask instructions.

   The legacy model keeps the opmask registers beside the CPU record and
   executes an opmask instruction by comparing memory at the instruction
   pointer with the instruction's core encoding. Each such instruction is
   one step of the core machine, whose state holds the opmask registers. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Machine Require sym.masks.MaskTrace sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.LinkedRun
  sym.masks.MaskTransfer sym.masks.PredicateFlags.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics BitWords RoundTrip Program.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.cursors.ScalarSim sym.cursors.FetchSim.
Import ListNotations.
Local Open Scope Z_scope.

Lemma bits_mask16 c ks k : (forall j, kbit c k j = (j <? 64)%nat && ks k j) ->
  bits_value 16 (kbit c k) = MaskTransfer.mask16 (ks k).
Proof.
  intro K;apply bits_value_ext;intros j J;rewrite K,(proj2(Nat.ltb_lt j 64) ltac:(lia));reflexivity.
Qed.

Lemma wr_mask_bank s carry ks c k f bank :
  (forall j, (j <? 64)%nat && f j = (j <? 64)%nat && bank k j) ->
  (forall r, r <> k -> forall j, bank r j = ks r j) ->
  related s carry ks c -> related s carry bank (set_mask c k f).
Proof.
  intros V O [A B C D E F]; constructor; try assumption.
  intros r j. rewrite kbit_set_mask. destruct (Nat.eqb_spec r k) as [->|N]; [apply V|].
  rewrite (O _ N j). apply F.
Qed.
Lemma wr_mask s carry ks c k v v' :
  (forall j, (j <? 64)%nat && v j = (j <? 64)%nat && v' j) ->
  related s carry ks c -> related s carry (put ks k v') (set_mask c k v).
Proof.
  intro V. apply wr_mask_bank.
  - intro j. unfold put. rewrite Nat.eqb_refl. apply V.
  - intros r N j. unfold put. now rewrite (proj2 (Nat.eqb_neq k r) ltac:(congruence)).
Qed.

(* The step taken when memory at RIP holds [legacy], which is [encode i]. *)
Lemma gated pol s carry ks c ip i legacy :
  well_formed s -> related s carry ks c -> rip c = ip -> valid i = true ->
  legacy = encode i ->
  MappedFetch.snapshot (LinkedCalls.mem s) ip (length legacy) = legacy ->
  step pol c = exec pol i (ip + Z.of_nat (length legacy)) c.
Proof.
  intros W R P V -> Snap. apply (step_encoded pol c ip i [] V);[|exact P].
  rewrite app_nil_r. intros j J. rewrite (rd_mem _ _ _ _ W R).
  exact (MappedFetch.snapshot_is_mapped _ _ _ Snap j J).
Qed.

(* VPMOVQ2M and KMOVW. *)
Theorem tick_sim pol op p ks q ks' c :
  MaskTransfer.tick op p ks = Some (q, ks') ->
  well_formed (LinkedRun.machine p) ->
  related (LinkedRun.machine p) (LinkedRun.carry p) ks c -> rip c = w64 (LinkedRun.ip p) ->
  exists c', step pol c = Some c' /\
    related (LinkedRun.machine q) (LinkedRun.carry q) ks' c' /\ rip c' = w64 (LinkedRun.ip q).
Proof.
  intros T W R P. destruct (MaskTransfer.tick_inv _ _ _ _ _ T) as [V [F End]].
  destruct (proj1 (LinkedRun.fetches_spec _ _) F) as [[Lo Hi] Map].
  pose proof (MappedFetch.snapshot_mapped _ _ _ Map) as Snap.
  assert (Vcore : valid op=true) by (destruct op;try discriminate V;exact V).
  pose proof (RoundTrip.encode_length _ Vcore) as Len.
  rewrite w64_small in P by lia.
  rewrite (gated pol _ _ _ _ _ op _ W R P Vcore eq_refl Snap).
  destruct op; try discriminate V; cbn [MaskTransfer.effect] in End; destruct End as [-> ->].
  - eexists; split; [reflexivity|split].
    + apply wr_pc, wr_mask; [|exact R]. intro j. unfold MaskTransfer.sign_bits.
      destruct (j <? 8)%nat eqn:J; [|now rewrite !andb_false_r].
      apply Nat.ltb_lt in J. now rewrite (rd_vec _ _ _ _ W R) by exact J.
    + cbn [LinkedRun.ip]. unfold rip. cbn [pc with_pc set_mask]. symmetry. exact (w64_idem _).
  - eexists; split; [reflexivity|split].
    + apply wr_pc, wr_reg; [|exact R]. f_equal. apply bits_mask16, (rel_k _ _ _ _ R).
    + cbn [LinkedRun.ip]. unfold rip. cbn [pc with_pc set_reg]. symmetry. exact (w64_idem _).
Qed.

(* KORTESTW. *)
Theorem test_sim pol k p ks q c :
  PredicateFlags.test k p ks = Some q ->
  well_formed (LinkedRun.machine p) ->
  related (LinkedRun.machine p) (LinkedRun.carry p) ks c -> rip c = w64 (LinkedRun.ip p) ->
  exists c', step pol c = Some c' /\
    related (LinkedRun.machine q) (LinkedRun.carry q) ks c' /\ rip c' = w64 (LinkedRun.ip q).
Proof.
  intros T W R P. unfold PredicateFlags.test, MaskTrace.TestMask in T.
  destruct (k <? 8)%nat eqn:K; [|discriminate].
  destruct (LinkedRun.fetches _ _) eqn:F; [|discriminate]. injection T as <-.
  destruct (proj1 (LinkedRun.fetches_spec _ _) F) as [[Lo Hi] Map].
  pose proof (MappedFetch.snapshot_mapped _ _ _ Map) as Snap.
  pose proof K as K'. apply Nat.ltb_lt in K'.
  assert (Vcore:valid (KORTESTW k k)=true) by (cbn [valid]; unfold k_ok; now rewrite K).
  pose proof (RoundTrip.encode_length _ Vcore) as Len.
  rewrite w64_small in P by lia.
  rewrite (gated pol _ _ _ _ _ (KORTESTW k k) _ W R P Vcore eq_refl Snap).
  assert (E : bits_value 16 (fun j => kbit c k j || kbit c k j) = MaskTransfer.mask16 (ks k)).
  { rewrite <- (bits_mask16 c ks k (rel_k _ _ _ _ R k)). apply bits_value_ext.
    intros j _. apply orb_diag. }
  eexists; split; [reflexivity|split].
  - unfold PredicateFlags.tested. cbn [LinkedRun.machine LinkedRun.carry]. rewrite E.
    apply wr_pc. eapply wr_zc. exact R.
  - assert (L : length (encode (KORTESTW k k)) = 4%nat)
      by (clear -K'; do 8 (destruct k as [|k]; [reflexivity|]); lia).
    unfold PredicateFlags.tested, rip. cbn [LinkedRun.ip pc with_pc set_flags]. rewrite L.
    symmetry. exact (w64_idem _).
Qed.


(* A mask-to-register move leaves the writer’s cursor log intact. Its
   zero-extended 16-bit result is also a valid 64-bit general register. *)
Lemma tick_frame op p ks q bank : MaskTransfer.tick op p ks=Some(q,bank) ->
 well_formed (LinkedRun.machine p) -> well_formed (LinkedRun.machine q) /\
 LinkedCalls.mem (LinkedRun.machine q)=LinkedCalls.mem (LinkedRun.machine p) /\
 LinkedRun.log q=LinkedRun.log p /\ word64 (LinkedRun.ip q).
Proof.
 intros T W;destruct (MaskTransfer.tick_inv _ _ _ _ _ T) as [V [_ E]].
 destruct op;try discriminate V;destruct E as [-> ->];
   cbn [MaskTransfer.effect LinkedRun.machine LinkedRun.log LinkedRun.ip];split.
 - exact W.
 - repeat split;try reflexivity;apply mod64_word.
 - apply set_wf;[exact W|];pose proof (proj1 (MaskTransfer.kmov_value (ks k)));unfold word64;lia.
 - repeat split;try reflexivity;apply mod64_word.
Qed.
