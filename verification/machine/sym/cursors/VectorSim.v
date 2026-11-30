(* Simulation of the vector instructions of the byte-level interpreter. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.cursors.StoreInstructions sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace.
From Machine Require sym.assembly.IndexedLoad sym.assembly.VectorMoves sym.assembly.QwordRegister
  sym.packing.Packed sym.packing.IndexedLoads sym.cursors.ScalarBytes.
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


Lemma sim_bcast_r d r : sim (VPBROADCASTQr d r) (L.BroadcastG d (gn r)).
Proof.
  begin. finish_update H. apply wr_vec; [|exact R]. intros j _. now rewrite (rd_reg _ _ _ _ W R).
Qed.
Lemma sim_bcast_rip d rel : sim (VPBROADCASTQm d (RipRel rel)) (L.BroadcastRip d rel).
Proof.
  begin. finish_update H. apply wr_vec; [|exact R]. intros j _.
  now rewrite (rd_load _ _ _ _ W R).
Qed.


(* Register arithmetic decoded by the qword-register decoder. *)
Ltac qop W R H :=
  cbn [L.qword_op option_map] in H; injection H as <- <-;
  eexists; split; [reflexivity|split; [|finish_pc]]; apply wr_pc;
  unfold L.vector_dest; apply wr_vec; [|exact R]; intros j J; rewrite masked0;
  cbn [vbin_lane vsrc_value bits]; rewrite ?(rd_vec _ _ _ _ W R) by exact J.

Lemma sim_vadd d a r :
  sim (VBIN VPADDQ d 0 false a (VReg r)) (L.QwordOp (QwordRegister.Alu (d, Instructions.Add a r))).
Proof. begin. qop W R H. unfold Bits.vpaddq. now rewrite low64_w64. Qed.
Lemma sim_vsub d a r :
  sim (VBIN VPSUBQ d 0 false a (VReg r)) (L.QwordOp (QwordRegister.Alu (d, Instructions.Sub a r))).
Proof. begin. qop W R H. unfold Bits.vpsubq. now rewrite low64_w64. Qed.
Lemma sim_vmul d a r :
  sim (VBIN VPMULLQ d 0 false a (VReg r)) (L.QwordOp (QwordRegister.Alu (d, Instructions.Mul a r))).
Proof. begin. qop W R H. unfold Bits.vpmullq. now rewrite low64_w64. Qed.
Lemma sim_vxor d a r :
  sim (VBIN VPXORQ d 0 false a (VReg r)) (L.QwordOp (QwordRegister.Alu (d, Instructions.Xor a r))).
Proof. begin. qop W R H. reflexivity. Qed.
Lemma sim_vand d a r :
  sim (VBIN VPANDQ d 0 false a (VReg r)) (L.QwordOp (QwordRegister.Alu (d, Instructions.And a r))).
Proof. begin. qop W R H. reflexivity. Qed.
Lemma sim_vmadd (high : bool) d a r :
  sim (VBIN (if high then VPMADD52HUQ else VPMADD52LUQ) d 0 false a (VReg r))
      (L.QwordOp (QwordRegister.Alu (d, Instructions.Madd high a r))).
Proof. begin. destruct high; qop W R H; reflexivity. Qed.
Lemma sim_vor d a r :
  sim (VBIN VPORQ d 0 false a (VReg r)) (L.QwordOp (QwordRegister.Or d a r)).
Proof. begin. qop W R H. symmetry. exact (w64_idem _). Qed.
Lemma sim_vcopy d r :
  sim (VMOV true d 0 false (VReg r)) (L.QwordOp (QwordRegister.Alu (d, Instructions.Copy r))).
Proof.
  begin. cbn [L.qword_op option_map] in H. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. cbn [bits].
  now rewrite (rd_vec _ _ _ _ W R) by exact J.
Qed.
Lemma sim_vshl d r count : 0 <= count ->
  sim (VSHIFT true d r count)
      (L.QwordOp (QwordRegister.Alu (d, Instructions.Shl r (Z.to_nat count)))).
Proof.
  intro C. begin. cbn [L.qword_op option_map] in H. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. cbn [bits].
  rewrite (rd_vec _ _ _ _ W R) by exact J. unfold Bits.vpsllq.
  now rewrite low64_w64, Z2Nat.id by exact C.
Qed.
Lemma sim_vshr d r count : 0 <= count ->
  sim (VSHIFT false d r count)
      (L.QwordOp (QwordRegister.Alu (d, Instructions.Shr r (Z.to_nat count)))).
Proof.
  intro C. begin. cbn [L.qword_op option_map] in H. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. cbn [bits].
  rewrite (rd_vec _ _ _ _ W R) by exact J. unfold Bits.vpsrlq. now rewrite Z2Nat.id by exact C.
Qed.
Lemma sim_vpermt2 d a r :
  sim (VBIN VPERMT2Q d 0 false a (VReg r)) (L.QwordOp (QwordRegister.Permute2 d a r)).
Proof.
  begin. cbn [L.qword_op option_map] in H. injection H as <- <-.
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

Lemma sim_vmemarith (sub : bool) d a b dd :
  sim (VBIN (if sub then VPSUBQ else VPADDQ) d 0 false a (VMem (Mem b None dd)))
      (L.QwordOp (QwordRegister.MemoryArithmetic sub d a (gn b) (disp_value 64 dd))).
Proof.
  begin. cbn [L.qword_op option_map] in H. injection H as <- <-.
  destruct sub; (eexists; split; [reflexivity|split; [|finish_pc]]); apply wr_pc;
  unfold L.vector_dest; (apply wr_vec; [|exact R]); intros j J; rewrite masked0;
  cbn [vbin_lane vsrc_value tuple]; rewrite (rd_vec _ _ _ _ W R) by exact J;
  rewrite (rd_vload _ _ _ _ W R), (rd_ea_base _ _ _ _ _ _ _ _ W R); unfold L.vector_load.
  - unfold Bits.vpsubq. now rewrite low64_w64.
  - unfold Bits.vpaddq. now rewrite low64_w64.
Qed.
Lemma sim_vsubrip d a rel :
  sim (VBIN VPSUBQ d 0 false a (VBcst (RipRel rel))) (L.QwordOp (QwordRegister.SubRip d a rel)).
Proof.
  begin. cbn [L.qword_op option_map] in H. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. rewrite masked0.
  cbn [vbin_lane vsrc_value tuple ea]. rewrite (rd_vec _ _ _ _ W R) by exact J.
  rewrite (rd_load _ _ _ _ W R). unfold Bits.vpsubq. now rewrite low64_w64.
Qed.
Lemma sim_valignedrip d rel :
  sim (VMOV true d 0 false (VMem (RipRel rel))) (L.QwordOp (QwordRegister.AlignedRip d rel)).
Proof.
  begin. cbn [L.qword_op] in H. unfold exec. cbn [tuple ea andb].
  change (word (o + (off + Z.of_nat n) + rel)) with (w64 (o + (off + Z.of_nat n) + rel)) in H.
  destruct (w64 (o + (off + Z.of_nat n) + rel) mod 64 =? 0); [|discriminate].
  cbn [option_map negb] in *. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. rewrite masked0.
  now rewrite (rd_vload _ _ _ _ W R).
Qed.

(* Aligned 64-byte rows. *)
Lemma sim_row_load d b dd :
  sim (VMOV true d 0 false (VMem (Mem b None dd)))
      (L.AlignedRow (VectorMoves.Row false d (gn b) (disp_value 64 dd))).
Proof.
  begin. cbn [VectorMoves.gpr VectorMoves.offset VectorMoves.zmm VectorMoves.writing] in H.
  unfold exec. cbn [tuple andb]. rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R).
  destruct (word (regs s (gn b) + disp_value 64 dd) mod 64 =? 0); [|discriminate].
  cbn [negb]. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  unfold L.vector_dest. apply wr_vec; [|exact R]. intros j J. rewrite masked0.
  now rewrite (rd_vload _ _ _ _ W R).
Qed.
Lemma sim_row_store r b dd :
  sim (VMOVstore true (Mem b None dd) 0 r)
      (L.AlignedRow (VectorMoves.Row true r (gn b) (disp_value 64 dd))).
Proof.
  begin. cbn [VectorMoves.gpr VectorMoves.offset VectorMoves.zmm VectorMoves.writing] in H.
  unfold exec. cbn [tuple andb]. rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R).
  destruct (word (regs s (gn b) + disp_value 64 dd) mod 64 =? 0); [|discriminate].
  cbn [negb]. injection H as <- <-. logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  apply wr_store; [reflexivity| |exact R].
  intros i I. now rewrite (rd_vbytes _ _ _ _ W R) by exact I.
Qed.
Lemma sim_output r b dd :
  sim (VMOVstore false (Mem b None dd) 0 r)
      (L.VectorMove (VectorMoves.Output r (gn b) (disp_value 64 dd))).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple andb].
  rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R). logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  apply wr_store; [reflexivity| |exact R].
  intros i I. now rewrite (rd_vbytes _ _ _ _ W R) by exact I.
Qed.
Lemma sim_lowword r b dd :
  sim (VMOVQstore (Mem b None dd) r) (L.VectorMove (VectorMoves.LowWord r (gn b) (disp_value 1 dd))).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple].
  rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R). logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  apply wr_store; [reflexivity| |exact R].
  intros i _. now rewrite (rd_vec _ _ _ _ W R) by lia.
Qed.
Lemma sim_extract r b dd imm :
  sim (VEXTRACTI64X4 (Mem b None dd) r imm)
      (L.VectorMove (VectorMoves.Extract r (gn b) (disp_value 32 dd) (imm =? 1))).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple].
  rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R). logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  apply wr_store; [reflexivity| |exact R].
  intros i I. unfold vbytes, vector_byte. change (0<=i<32) in I.
  assert (Q : (Z.to_nat (i / 8) < 4)%nat).
  { apply Nat2Z.inj_lt. rewrite Z2Nat.id by (apply Z.div_pos; lia).
    apply Z.div_lt_upper_bound; lia. }
  destruct (imm =? 1); now rewrite (rd_vec _ _ _ _ W R) by lia.
Qed.

(* 256-bit moves. *)
Lemma sim_loady d b : sim (VMOVDQUy d (Mem b None NoDisp)) (L.LoadY d (L.Address (gn b) None 0)).
Proof.
  begin. finish_update H. apply wr_vec; [|exact R]. intros j J.
  rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R). destruct (j <? 4)%nat; [|reflexivity].
  rewrite (rd_vload _ _ _ _ W R). unfold L.effective. now rewrite !Z.add_0_r.
Qed.
Lemma sim_storey (aligned : bool) a r x : laddr 1 a = Some x ->
  sim (VMOVDQy_store aligned a r) (if aligned then L.StoreAlignedY r x else L.StoreY r x).
Proof.
  intro A. begin. unfold exec. cbn [tuple]. rewrite (rd_ea _ _ _ _ W R _ _ _ _ A).
  assert (P : forall i, 0 <= i < Z.of_nat 32 ->
            vbytes (lane c r) i mod 256 = vector_byte (fun j => vectors s j r) i mod 256).
  { intros i I. change (0<=i<32) in I. now rewrite (rd_vbytes _ _ _ _ W R) by lia. }
  destruct aligned; cbn [L.step andb negb] in *.
  - destruct (L.effective s x mod 32 =? 0); [|discriminate]. cbn [negb].
    injection H as <- <-. logged_store Safe. cbn [option_map].
    eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
    apply wr_store; [reflexivity|exact P|exact R].
  - injection H as <- <-. logged_store Safe. cbn [option_map].
    eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
    apply wr_store; [reflexivity|exact P|exact R].
Qed.

Lemma sim_zeroupper : sim VZEROUPPER L.ZeroUpper.
Proof.
  begin. injection H as <- <-. eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  destruct R as [A B C D E K]; constructor; try assumption.
  intros z j J. specialize (B z j J). unfold lane in *. cbn [vecs vectors L.cpu_state].
  destruct (z <? 16)%nat; cbn [andb]; [|exact B].
  destruct j as [|[|j]]; cbn [Nat.leb]; try exact B; reflexivity.
Qed.

(* Instructions the legacy interpreter evaluates through its indexed-load
   summary. The summary of one instruction changes one vector register. *)
Lemma sim_unpack (high : bool) d a r :
  sim (VBIN (if high then VPUNPCKHQDQ else VPUNPCKLQDQ) d 0 false a (VReg r))
      (L.VectorMove (VectorMoves.Input (IndexedLoad.UnpackWords high d a r))).
Proof.
  begin. injection H as <- <-.
  assert (X : exists c', exec pol (VBIN (if high then VPUNPCKHQDQ else VPUNPCKLQDQ) d 0 false a (VReg r))
                (o + (off + Z.of_nat n)) c = Some (with_pc c' (o + (off + Z.of_nat n))) /\
              related (IndexedLoads.execute [IndexedLoad.UnpackWords high d a r] s) carry ks c').
  { destruct high; (eexists; split; [reflexivity|]);
    (apply wr_vec_ext with (s := s); [reflexivity| |reflexivity|reflexivity|exact R]);
    intros j x J; unfold IndexedLoads.execute, IndexedLoads.summary;
    cbn [fold_left IndexedLoads.step IndexedLoads.initial IndexedLoads.vec IndexedLoads.gp vectors];
    unfold Packed.update; destruct (Nat.eqb x d); try reflexivity;
    rewrite masked0; cbn [vbin_lane vsrc_value Packed.unpack_source IndexedLoads.eval];
    rewrite ?Nat.add_0_r;
    assert (I : (2 * (j / 2) + 1 < 8)%nat /\ (2 * (j / 2) < 8)%nat)
      by (pose proof (Nat.div_mod_eq j 2); pose proof (Nat.mod_upper_bound j 2); lia);
    destruct (Nat.even j); now rewrite (rd_vec _ _ _ _ W R) by tauto. }
  destruct X as [c' [E Rel]]. exists (with_pc c' (o + (off + Z.of_nat n))).
  split; [exact E|split; [now apply wr_pc|finish_pc]].
Qed.

Ltac summary_fields :=
  unfold IndexedLoads.execute, IndexedLoads.summary;
  cbn [fold_left IndexedLoads.step IndexedLoads.initial IndexedLoads.vec IndexedLoads.gp
       IndexedLoads.zf IndexedLoads.loads vectors regs flag LinkedCalls.mem L.cpu_state
       IndexedLoads.effective IndexedLoad.base IndexedLoad.indexed IndexedLoad.displacement].
Ltac by_summary s R :=
  apply wr_vec_ext with (s := s); [reflexivity| |reflexivity|reflexivity|exact R].

Lemma sim_shuffle d a b imm :
  sim (VSHUFI64X2 d a b imm)
      (L.VectorMove (VectorMoves.Input (IndexedLoad.ShuffleWords d a b (Z.to_nat imm)))).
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
Lemma sim_loadz d b dd :
  sim (VMOV false d 0 false (VMem (Mem b None dd)))
      (L.VectorMove (VectorMoves.Input
         (IndexedLoad.LoadZ d (IndexedLoad.Addr (gn b) false (disp_value 64 dd))))).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple andb].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc. by_summary s R.
  intros j x J. summary_fields. unfold Packed.update. destruct (Nat.eqb x d); [|reflexivity].
  rewrite masked0. cbn [IndexedLoads.eval].
  now rewrite (rd_vload _ _ _ _ W R), (rd_ea_base _ _ _ _ _ _ _ _ W R).
Qed.
Lemma sim_inserty d r b dd imm :
  sim (VINSERTI64X4 d r (Mem b None dd) imm)
      (L.VectorMove (VectorMoves.Input
         (IndexedLoad.InsertY d r (IndexedLoad.Addr (gn b) false (disp_value 32 dd)) (imm =? 1)))).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc. by_summary s R.
  intros j x J. summary_fields. unfold Packed.update. destruct (Nat.eqb x d); [|reflexivity].
  destruct (Bool.eqb (4 <=? j)%nat (imm =? 1)); cbn [IndexedLoads.eval].
  - now rewrite (rd_vload _ _ _ _ W R), (rd_ea_base _ _ _ _ _ _ _ _ W R).
  - now rewrite (rd_vec _ _ _ _ W R) by exact J.
Qed.
Lemma sim_loady' d b dd :
  sim (VMOVDQUy d (Mem b None dd))
      (L.VectorMove (VectorMoves.Input
         (IndexedLoad.LoadY d (IndexedLoad.Addr (gn b) false (disp_value 1 dd))))).
Proof.
  begin. injection H as <- <-. unfold exec. cbn [tuple].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc. by_summary s R.
  intros j x J. summary_fields. unfold Packed.update. destruct (Nat.eqb x d); [|reflexivity].
  destruct (j <? 4)%nat; cbn [IndexedLoads.eval]; [|reflexivity].
  now rewrite (rd_vload _ _ _ _ W R), (rd_ea_base _ _ _ _ _ _ _ _ W R).
Qed.
