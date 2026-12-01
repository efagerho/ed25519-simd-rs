(* Simulation of the vector instructions of the byte-level interpreter. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.cursors.StoreInstructions sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace.
From Machine Require sym.assembly.IndexedLoad sym.packing.Packed sym.packing.IndexedLoads sym.cursors.ScalarBytes.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.cursors.ScalarSim.
Import ListNotations.
Local Open Scope Z_scope.

Lemma masked0 c z d f j : masked c 0 z d f j = f j.
Proof. reflexivity. Qed.

Section Reads.
Variables (s : cpu) (carry : option bool) (ks : nat -> nat -> bool) (c : state).
Hypotheses (W : well_formed s) (R : related s carry ks c).

Lemma rd_vload a j : vload c a j = read_word (LinkedCalls.mem s) (a + 8 * Z.of_nat j).
Proof. unfold vload. apply (rd_load _ _ _ _ W R). Qed.
Lemma rd_vbytes z i : 0 <= i < 64 ->
  vbytes (lane c z) i = vector_byte (fun j => vectors s j z) i.
Proof.
  intro I. unfold vbytes, vector_byte. rewrite (rd_vec _ _ _ _ W R); [reflexivity|].
  apply Nat2Z.inj_lt. rewrite Z2Nat.id by (apply Z.div_pos; lia).
  apply Z.div_lt_upper_bound; lia.
Qed.
End Reads.

(* A legacy state that differs from [s] in one vector register. *)
Lemma wr_vec_ext s s' carry ks c z v :
  (forall r, regs s' r = regs s r) ->
  (forall j x, (j < 8)%nat ->
     w64 (vectors s' j x) = if Nat.eqb x z then w64 (v j) else w64 (vectors s j x)) ->
  flag s' = flag s -> (forall a, LinkedCalls.mem s' a = LinkedCalls.mem s a) ->
  related s carry ks c -> related s' carry ks (set_vec c z v).
Proof.
  intros G V F M [A B C D E K]; constructor; try assumption.
  - intro g. rewrite G. exact (A g).
  - intros x j J. rewrite lane_set_vec, V by exact J. destruct (Nat.eqb x z); [reflexivity|apply B, J].
  - rewrite F. exact C.
  - intro a. rewrite M. exact (E a).
Qed.


Lemma sim_bcast_r d r : sim (VPBROADCASTQr d r).
Proof.
  begin. finish_update H. apply wr_vec; [|exact R]. intros j _. now rewrite (rd_reg _ _ _ _ W R).
Qed.
Lemma sim_bcast_rip d rel : sim (VPBROADCASTQm d (RipRel rel)).
Proof.
  begin. finish_update H. apply wr_vec; [|exact R]. intros j _.
  now rewrite (rd_load _ _ _ _ W R).
Qed.


(* Register arithmetic on qword lanes. *)
Ltac qop W R H :=
  rewrite L.qword_op_at in H; cbn [L.qword_at option_map] in H; injection H as <- <-;
  eexists; split; [reflexivity|split; [|finish_pc]]; apply wr_pc;
  unfold L.vector_dest; apply wr_vec; [|exact R]; intros j J; rewrite ?masked0;
  cbn [vbin_lane vsrc_value bits operand_bits]; rewrite ?(rd_vec _ _ _ _ W R) by exact J.

Lemma sim_vadd d a r : sim (VBIN VPADDQ d 0 false a (VReg r)).
Proof. begin. qop W R H. unfold Bits.vpaddq. reflexivity. Qed.
Lemma sim_vsub d a r : sim (VBIN VPSUBQ d 0 false a (VReg r)).
Proof. begin. qop W R H. unfold Bits.vpsubq. reflexivity. Qed.
Lemma sim_vmul d a r : sim (VBIN VPMULLQ d 0 false a (VReg r)).
Proof. begin. qop W R H. unfold Bits.vpmullq. reflexivity. Qed.
Lemma sim_vxor d a r : sim (VBIN VPXORQ d 0 false a (VReg r)).
Proof. begin. qop W R H. reflexivity. Qed.
Lemma sim_vand d a r : sim (VBIN VPANDQ d 0 false a (VReg r)).
Proof. begin. qop W R H. reflexivity. Qed.
Lemma sim_vmadd (high : bool) d a r :
  sim (VBIN (if high then VPMADD52HUQ else VPMADD52LUQ) d 0 false a (VReg r)).
Proof. destruct high; begin; qop W R H; reflexivity. Qed.
Lemma sim_vor d a r : sim (VBIN VPORQ d 0 false a (VReg r)).
Proof. begin. qop W R H. symmetry. exact (w64_idem _). Qed.
Lemma sim_vcopy d r : sim (VMOV true d 0 false (VReg r)).
Proof. begin. qop W R H. reflexivity. Qed.
Lemma sim_vshift (to_left : bool) d r count : 0 <= count -> sim (VSHIFT to_left d r count).
Proof.
  intro C. begin. qop W R H. destruct to_left; unfold Bits.vpsllq, Bits.vpsrlq; now rewrite Z2Nat.id by exact C.
Qed.
Lemma sim_vpermt2 d a r : sim (VBIN VPERMT2Q d 0 false a (VReg r)).
Proof.
  begin. rewrite L.qword_op_at in H; cbn [L.qword_at option_map] in H. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. rewrite masked0.
  cbn [vbin_lane vsrc_value]. rewrite (rd_vec _ _ _ _ W R _ j) by exact J.
  assert (I : (Z.to_nat (vectors s j a mod 16 mod 8) < 8)%nat).
  { apply Nat2Z.inj_lt. rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia).
    apply Z.mod_pos_bound; lia. }
  destruct (vectors s j a mod 16 <? 8); now rewrite (rd_vec _ _ _ _ W R) by exact I.
Qed.

(* Memory operands with a base register and a displacement. *)
Lemma rd_ea_base s carry ks c N next b dd : well_formed s -> related s carry ks c ->
  ea c N next (Mem b None dd) = word (regs s (gn b) + disp_value N dd).
Proof. intros W R. cbn [ea]. now rewrite (rd_reg _ _ _ _ W R), Z.add_0_r. Qed.
(* The same, with the displacement as the interpreter reads it. *)
Ltac base_ea W R := rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R),
  <- ?L.disp_x64_value, <- ?L.disp_x32_value, <- ?L.disp_x1_value.

Lemma sim_vmemarith (sub : bool) d a b dd :
  sim (VBIN (if sub then VPSUBQ else VPADDQ) d 0 false a (VMem (Mem b None dd))).
Proof.
  destruct sub; begin; rewrite L.qword_op_at in H; cbn [L.qword_at option_map] in H; injection H as <- <-;
  (eexists; split; [reflexivity|split; [|finish_pc]]); apply wr_pc;
  unfold L.vector_dest; (apply wr_vec; [|exact R]); intros j J; rewrite masked0;
  cbn [vbin_lane vsrc_value tuple]; rewrite (rd_vec _ _ _ _ W R) by exact J;
  rewrite (rd_vload _ _ _ _ W R); base_ea W R; unfold L.vector_load.
  - unfold Bits.vpsubq. reflexivity.
  - unfold Bits.vpaddq. reflexivity.
Qed.
Lemma sim_vsubrip d a rel : sim (VBIN VPSUBQ d 0 false a (VBcst (RipRel rel))).
Proof.
  begin. rewrite L.qword_op_at in H; cbn [L.qword_at option_map] in H. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. rewrite masked0.
  cbn [vbin_lane vsrc_value tuple ea]. rewrite (rd_vec _ _ _ _ W R) by exact J.
  rewrite (rd_load _ _ _ _ W R). unfold Bits.vpsubq. reflexivity.
Qed.
Lemma sim_valignedrip d rel : sim (VMOV true d 0 false (VMem (RipRel rel))).
Proof.
  begin. rewrite L.qword_op_at in H. cbn [L.qword_at] in H. unfold exec. cbn [tuple ea andb].
  change (word (o + (off + Z.of_nat n) + rel)) with (w64 (o + (off + Z.of_nat n) + rel)) in H.
  destruct (w64 (o + (off + Z.of_nat n) + rel) mod 64 =? 0); [|discriminate].
  cbn [option_map negb] in *. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. rewrite masked0.
  now rewrite (rd_vload _ _ _ _ W R).
Qed.

(* Aligned 64-byte rows. *)
Lemma sim_row_load d b dd : sim (VMOV true d 0 false (VMem (Mem b None dd))).
Proof.
  begin. unfold exec. cbn [tuple andb]. base_ea W R.
  destruct (word (regs s (gn b) + L.disp_x64 dd) mod 64 =? 0); [|discriminate].
  cbn [negb]. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. rewrite masked0.
  now rewrite (rd_vload _ _ _ _ W R).
Qed.
Lemma sim_row_store r b dd : sim (VMOVstore true (Mem b None dd) 0 r).
Proof.
  begin. unfold exec. cbn [tuple andb]. base_ea W R.
  destruct (word (regs s (gn b) + L.disp_x64 dd) mod 64 =? 0); [|discriminate].
  cbn [negb]. injection H as <- <-. logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  apply wr_store; [reflexivity| |exact R].
  intros i I. now rewrite (rd_vbytes _ _ _ _ W R) by exact I.
Qed.
Lemma sim_output r b dd : sim (VMOVstore false (Mem b None dd) 0 r).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple andb].
  base_ea W R. logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  apply wr_store; [reflexivity| |exact R].
  intros i I. now rewrite (rd_vbytes _ _ _ _ W R) by exact I.
Qed.
Lemma sim_lowword r b dd : sim (VMOVQstore (Mem b None dd) r).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple].
  base_ea W R. logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  apply wr_store; [reflexivity| |exact R].
  intros i _. now rewrite (rd_vec _ _ _ _ W R) by lia.
Qed.
Lemma sim_extract r b dd imm : sim (VEXTRACTI64X4 (Mem b None dd) r imm).
Proof.
  begin. rewrite L.is_one_eqb in H. injection H as <- <-. unfold exec. cbn [tuple].
  base_ea W R. logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  apply wr_store; [reflexivity| |exact R].
  intros i I. unfold vbytes, vector_byte. change (0<=i<32) in I.
  assert (Q : (Z.to_nat (i / 8) < 4)%nat).
  { apply Nat2Z.inj_lt. rewrite Z2Nat.id by (apply Z.div_pos; lia).
    apply Z.div_lt_upper_bound; lia. }
  destruct (imm =? 1); now rewrite (rd_vec _ _ _ _ W R) by lia.
Qed.

(* 256-bit stores. *)
Lemma sim_storey (aligned : bool) b ix dd r : sim (VMOVDQy_store aligned (Mem b ix dd) r).
Proof.
  destruct aligned; begin; unfold exec; cbn [tuple]; rewrite (rd_ea _ _ _ _ W R);
  assert (P : forall i, 0 <= i < Z.of_nat 32 ->
            vbytes (lane c r) i mod 256 = vector_byte (fun j => vectors s j r) i mod 256)
    by (intros i I; change (0<=i<32) in I; now rewrite (rd_vbytes _ _ _ _ W R) by lia);
  cbn [andb negb] in *.
  - destruct (L.effective s (gn b) (L.scaled_index gn ix) (L.disp_x1 dd) mod 32 =? 0); [|discriminate]. cbn [negb].
    injection H as <- <-. logged_store Safe. cbn [option_map].
    eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
    apply wr_store; [reflexivity|exact P|exact R].
  - injection H as <- <-. logged_store Safe. cbn [option_map].
    eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
    apply wr_store; [reflexivity|exact P|exact R].
Qed.

Lemma sim_zeroupper : sim VZEROUPPER.
Proof.
  begin. injection H as <- <-. eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  destruct R as [A B C D E K]; constructor; try assumption.
  intros z j J. specialize (B z j J). unfold lane in *. cbn [vecs vectors L.cpu_state].
  destruct (z <? 16)%nat; cbn [andb]; [|exact B].
  destruct j as [|[|j]]; cbn [Nat.leb]; try exact B; reflexivity.
Qed.

(* Instructions the legacy interpreter evaluates through its indexed-load
   summary. The summary of one instruction changes one vector register. *)
Ltac summary_fields :=
  unfold IndexedLoads.execute, IndexedLoads.summary;
  cbn [fold_left IndexedLoads.step IndexedLoad.of_core IndexedLoads.setv IndexedLoads.read_operand
       IndexedLoads.at_lane IndexedLoads.initial IndexedLoads.vec IndexedLoads.gp
       IndexedLoads.zf IndexedLoads.loads vectors regs flag LinkedCalls.mem L.cpu_state
       IndexedLoads.effective IndexedLoad.base IndexedLoad.indexed IndexedLoad.displacement].
Ltac by_summary s R :=
  apply wr_vec_ext with (s := s); [reflexivity| |reflexivity|reflexivity|exact R].
Ltac summary_ea W R := rewrite (rd_vload _ _ _ _ W R), (rd_ea_base _ _ _ _ _ _ _ _ W R).

Lemma sim_unpack (high : bool) d a r :
  sim (VBIN (if high then VPUNPCKHQDQ else VPUNPCKLQDQ) d 0 false a (VReg r)).
Proof.
  destruct high; begin; injection H as <- <-;
  (eexists; split; [reflexivity|split; [|finish_pc]]); apply wr_pc; by_summary s R;
  intros j x J; summary_fields; unfold Packed.update; (destruct (Nat.eqb x d); [|reflexivity]);
  rewrite masked0; cbn [vbin_lane vsrc_value Packed.unpack_source IndexedLoads.eval];
  rewrite ?Nat.add_0_r;
  assert (I : (2 * (j / 2) + 1 < 8)%nat /\ (2 * (j / 2) < 8)%nat)
    by (pose proof (Nat.div_mod_eq j 2); pose proof (Nat.mod_upper_bound j 2); lia);
  destruct (Nat.even j); now rewrite (rd_vec _ _ _ _ W R) by tauto.
Qed.

Lemma sim_shuffle d a b imm : sim (VSHUFI64X2 d a b imm).
Proof.
  begin. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc. by_summary s R.
  intros j x J. summary_fields. unfold Packed.update. destruct (Nat.eqb x d); [|reflexivity].
  cbn [Packed.shuffle_source IndexedLoads.eval].
  assert (I : (2 * (Z.to_nat imm / 4 ^ (j / 2) mod 4) + j mod 2 < 8)%nat).
  { pose proof (Nat.mod_upper_bound (Z.to_nat imm / 4 ^ (j / 2)) 4).
    pose proof (Nat.mod_upper_bound j 2). lia. }
  destruct (j / 2 <? 2)%nat; now rewrite (rd_vec _ _ _ _ W R) by exact I.
Qed.
Lemma sim_loadz d b dd : sim (VMOV false d 0 false (VMem (Mem b None dd))).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple andb].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc. by_summary s R.
  intros j x J. summary_fields. unfold Packed.update. destruct (Nat.eqb x d); [|reflexivity].
  rewrite masked0. cbn [IndexedLoads.eval]. now summary_ea W R.
Qed.
Lemma sim_inserty d r b dd imm : sim (VINSERTI64X4 d r (Mem b None dd) imm).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc. by_summary s R.
  intros j x J. summary_fields. unfold Packed.update. destruct (Nat.eqb x d); [|reflexivity].
  destruct (Bool.eqb (4 <=? j)%nat (imm =? 1)); cbn [IndexedLoads.eval].
  - now summary_ea W R.
  - now rewrite (rd_vec _ _ _ _ W R) by exact J.
Qed.
(* A 256-bit load reads through the summary, or as the scalar forms do. *)
Lemma sim_loady d b dd : sim (VMOVDQUy d (Mem b None dd)).
Proof.
  assert (G : forall o off n s carry ks c t ws pol, well_formed s -> related s carry ks c ->
    Some (L.State (L.Running (off + Z.of_nat n))
      (IndexedLoads.execute [VMOVDQUy d (Mem b None dd)] s) carry, @nil WriteTrace.store) = Some (t, ws) ->
    exists c', exec pol (VMOVDQUy d (Mem b None dd)) (o + (off + Z.of_nat n)) c = Some c' /\
      related (L.cpu_state t) (L.cf t) ks c' /\ w64 (pc c') = w64 (at_loc o (L.loc t))).
  { intros o off n s carry ks c t ws pol W R H. injection H as <- <-. unfold exec. cbn [tuple].
    eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc. by_summary s R.
    intros j x J. summary_fields. unfold Packed.update. destruct (Nat.eqb x d); [|reflexivity].
    destruct (j <? 4)%nat; cbn [IndexedLoads.eval]; [|reflexivity]. now summary_ea W R. }
  destruct dd; try (begin; exact (G _ _ _ _ _ _ _ _ _ _ W R H)).
  begin. destruct (L.source_index b); [|exact (G _ _ _ _ _ _ _ _ _ _ W R H)].
  finish_update H. apply wr_vec; [|exact R]. intros j J.
  rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R). destruct (j <? 4)%nat; [|reflexivity].
  rewrite (rd_vload _ _ _ _ W R). cbn [L.effective disp_value]. now rewrite !Z.add_0_r.
Qed.
