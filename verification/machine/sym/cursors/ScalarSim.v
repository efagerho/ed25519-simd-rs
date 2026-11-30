(* Each instruction of the byte-level interpreter is simulated by the core
   instruction that stands for it. Scalar instructions. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.cursors.StoreInstructions sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace.
From Machine Require sym.cursors.ScalarBytes.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related.
Import ListNotations.
Local Open Scope Z_scope.

(* Absolute address of a legacy location. *)
Definition at_loc (o : Z) (l : L.location) : Z :=
  match l with L.Running off => o + off | L.Returned ip => ip end.

(* [op] executed by the legacy interpreter is matched by [i] on the core. *)
Definition sim (i : instr) (op : L.instruction) : Prop :=
  forall o off n s carry ks c t ws pol,
  well_formed s -> related s carry ks c ->
  L.step o off n op s carry = Some (t, ws) ->
  confined (fun x=>writable pol x=true) ws ->
  exists c', exec pol i (o + (off + Z.of_nat n)) c = Some c' /\
    related (L.cpu_state t) (L.cf t) ks c' /\ w64 (pc c') = w64 (at_loc o (L.loc t)).

Lemma sub_zero m x y : 0 <= x < m -> 0 <= y < m -> ((x - y) mod m =? 0) = (x =? y).
Proof.
  intros X Y. destruct (Z.eqb_spec x y) as [->|N].
  - now rewrite Z.sub_diag, Z.mod_0_l by lia.
  - apply Z.eqb_neq. intro H. destruct (Z_lt_ge_dec x y).
    + replace (x - y) with (x - y + m + (-1) * m) in H by ring.
      rewrite Z.mod_add, Z.mod_small in H by lia. lia.
    + rewrite Z.mod_small in H by lia. lia.
Qed.
Lemma land_mod a b n : 0 <= n -> Z.land (a mod 2^n) (b mod 2^n) = Z.land a b mod 2^n.
Proof.
  intro N. rewrite <- !Z.land_ones by exact N.
  rewrite <- Z.land_assoc, (Z.land_comm (Z.ones n)), <- !Z.land_assoc, Z.land_diag.
  now rewrite !Z.land_assoc.
Qed.

(* Legacy state shapes, as the [wr_*] lemmas expect them. *)
Lemma wr_zf s carry ks c z : related s carry ks c ->
  related (L.with_zf s z) carry ks (set_zf c (Some z)).
Proof. intro R. unfold L.with_zf, set_zf. eapply wr_flags; [reflexivity|exact (rel_cf _ _ _ _ R)|exact R]. Qed.
Lemma wr_zc s carry ks c z k : related s carry ks c ->
  related (L.with_zf s z) (Some k) ks (set_flags c (Some z) (Some k)).
Proof. intro R. unfold L.with_zf. eapply wr_flags; [reflexivity|reflexivity|exact R]. Qed.
Lemma wr_same s carry ks c g v : w64 v = reg c g ->
  related s carry ks c -> related s carry ks (set_reg c g v).
Proof.
  intros V [A B C D E F]; constructor; try assumption.
  intro x. rewrite reg_set_reg. destruct (gpr_eqb x g) eqn:X; [|apply A].
  apply gpr_eqb_eq in X; subst x. now rewrite V.
Qed.
Lemma wr_low s carry ks c g v v' : well_formed s -> v mod 256 = v' mod 256 ->
  related s carry ks c -> related (L.low_byte s (gn g) v') carry ks (set_low_byte c g v).
Proof.
  intros W V R. unfold L.low_byte, set_low_byte. apply wr_reg; [|exact R].
  now rewrite (rd_reg _ _ _ _ W R), V.
Qed.

Ltac finish_pc := cbn [pc with_pc at_loc L.loc]; f_equal; ring.
Ltac pows :=
  change (Z.pow_pos 2 64) with (2^64) in *; change (Z.pow_pos 2 32) with (2^32) in *;
  change (Z.pow_pos 2 8) with (2^8) in *.
Ltac begin := intros o off n s carry ks c t ws pol W R H Safe; cbn [L.step] in H; pows.
Ltac rd W R := rewrite ?(rd_reg _ _ _ _ W R), ?(rd_load _ _ _ _ W R), ?(rd_mem _ _ _ _ W R).
(* The legacy step moved to the next instruction with state [st]. *)
Ltac finish_update H := injection H as <- <-; eexists; split; [reflexivity|split; [|finish_pc]]; apply wr_pc.

Lemma sim_copy64 d r : sim (MOVrr W64 d r) (L.CopyG (gn d) (gn r)).
Proof. begin. finish_update H. apply wr_reg; [|exact R]. rewrite (rd_reg _ _ _ _ W R). exact (w64_idem _). Qed.
Lemma sim_copy32 d r : sim (MOVrr W32 d r) (L.Copy32 (gn d) (gn r)).
Proof. begin. finish_update H. apply wr_reg; [|exact R]. cbn [width_bits]; pows. now rewrite (rd_reg _ _ _ _ W R). Qed.
Lemma sim_load64 d a x : laddr 1 a = Some x -> sim (MOVrm W64 d a) (L.Load64 (gn d) x).
Proof.
  intro A. begin. finish_update H. apply wr_reg; [|exact R].
  now rewrite (rd_ea _ _ _ _ W R _ _ _ _ A), (rd_load _ _ _ _ W R).
Qed.
Lemma sim_load32 d a x : laddr 1 a = Some x -> sim (MOVrm W32 d a) (L.Load32 (gn d) x).
Proof.
  intro A. begin. finish_update H. apply wr_reg; [|exact R].
  now rewrite (rd_ea _ _ _ _ W R _ _ _ _ A), (rd_load _ _ _ _ W R).
Qed.
Lemma sim_load8 d a x : laddr 1 a = Some x -> sim (MOVrm8 d a) (L.Load8 (gn d) x).
Proof.
  intro A. begin. finish_update H. apply wr_low; [exact W| |exact R].
  now rewrite (rd_ea _ _ _ _ W R _ _ _ _ A), (rd_mem _ _ _ _ W R).
Qed.
Lemma sim_imm32 d imm : sim (MOVri32 d imm) (L.Imm32 (gn d) imm).
Proof. begin. finish_update H. now apply wr_reg. Qed.
Lemma sim_imm64 d imm : sim (MOVri64 d imm) (L.Imm64 (gn d) imm).
Proof. begin. finish_update H. apply wr_reg; [|exact R]. reflexivity. Qed.
Lemma sim_extend d r : sim (MOVZXrr8 d r) (L.ExtendByte (gn d) (gn r)).
Proof. begin. finish_update H. apply wr_reg; [|exact R]. now rewrite (rd_reg _ _ _ _ W R). Qed.
Lemma sim_loadzx8 d a x : laddr 1 a = Some x -> sim (MOVZXrm false d a) (L.LoadZX8 (gn d) x).
Proof.
  intro A. begin. finish_update H. apply wr_reg; [|exact R].
  rewrite (rd_ea _ _ _ _ W R _ _ _ _ A). cbn [load read_le]. rewrite (rd_mem _ _ _ _ W R).
  rewrite Z.mul_0_r, Z.add_0_r. f_equal. symmetry. apply Z.mod_small, (proj2 (proj2 W)).
Qed.
Lemma sim_lea d a x : laddr 1 a = Some x -> sim (LEA d a) (L.LeaG (gn d) x).
Proof. intro A. begin. finish_update H. apply wr_reg; [|exact R]. now rewrite (rd_ea _ _ _ _ W R _ _ _ _ A). Qed.

(* Stores. The legacy step records the store as an event; the memories agree. *)
Lemma wr_store s carry ks c ip a a' (n : nat) p p' :
  a = a' -> (forall i, 0 <= i < Z.of_nat n -> p i mod 256 = p' i mod 256) ->
  related s carry ks c ->
  related (with_words s (regs s) (commit (LinkedCalls.mem s) (Store ip a' n p'))) carry ks
          (with_mem c (write_mem (mem c) a (Z.of_nat n) p)).
Proof. intros -> P R. now apply wr_mem. Qed.


Lemma store_allowed pol s a n f w :
  address w=a -> size w=n -> permits (fun x=>writable pol x=true) w ->
  store pol s a n f=Some (with_mem s (write_mem (mem s) a (Z.of_nat n) f)).
Proof.
 intros <- <- Allowed. unfold store.
 assert (P:permitted pol (address w) (size w)=true).
 { unfold permitted. apply forallb_forall. intros i I;apply in_seq in I.
   apply Allowed;unfold touches;lia. }
 now rewrite P.
Qed.

(* The store's range must be the very event produced by this step,
   even when its payload is the old contents of memory. *)
Ltac logged_store Safe :=
  let Allow := fresh "Allow" in pose proof (Forall_inv Safe) as Allow;
  match type of Allow with permits _ ?w => rewrite (store_allowed _ _ _ _ _ w eq_refl eq_refl Allow) end.

Lemma sim_store64 a r x : laddr 1 a = Some x -> sim (MOVmr W64 a r) (L.Store64 (gn r) x).
Proof.
  intro A. begin. injection H as <- <-. unfold exec;cbn [tuple].
  rewrite (rd_ea _ _ _ _ W R _ _ _ _ A). logged_store Safe.
  eexists;split;[reflexivity|split;[|finish_pc]]. apply wr_pc,wr_store; [reflexivity| |exact R].
  intros i _. now rewrite (rd_reg _ _ _ _ W R).
Qed.
Lemma sim_storebyte a r x : laddr 1 a = Some x -> sim (MOVmr8 a r) (L.StoreByte (gn r) x).
Proof.
  intro A. begin. injection H as <- <-. unfold exec;cbn [tuple].
  rewrite (rd_ea _ _ _ _ W R _ _ _ _ A). logged_store Safe.
  eexists;split;[reflexivity|split;[|finish_pc]]. apply wr_pc,wr_store; [reflexivity| |exact R].
  intros i _. now rewrite (rd_reg _ _ _ _ W R).
Qed.
Lemma sim_store8 b ix r :
  sim (MOVmr8 (Mem b (Some (ix, S1)) NoDisp) r) (L.Store8 (IndexedByte (gn r) (gn b) (gn ix))).
Proof.
  begin. unfold byte_step, byte_store in H. cbn [source base index] in H. injection H as <- <-.
  unfold exec;cbn [tuple ea disp_value scale_factor]. rewrite !(rd_reg _ _ _ _ W R).
  replace (regs s (gn b)+regs s (gn ix)*1+0) with (regs s (gn b)+regs s (gn ix)) by ring.
  logged_store Safe. eexists;split;[reflexivity|split;[|finish_pc]]. apply wr_pc,wr_store;auto.
Qed.
Lemma sim_storeimm a imm x : laddr 1 a = Some x -> sim (MOVmsi a imm) (L.StoreImmediate x imm).
Proof.
  intro A. begin. injection H as <- <-. unfold exec;cbn [tuple].
  rewrite (rd_ea _ _ _ _ W R _ _ _ _ A). logged_store Safe.
  eexists;split;[reflexivity|split;[|finish_pc]]. apply wr_pc,wr_store; [reflexivity| |exact R].
  reflexivity.
Qed.

(* Arithmetic and flags. *)

Lemma sim_compare d r : sim (ALUrr Cmp W64 d r) (L.Compare (gn d) (gn r)).
Proof.
  begin. finish_update H. cbn [writes_result width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  pose proof (proj1 W (gn d)) as D. pose proof (proj1 W (gn r)) as S. unfold word64 in *.
  unfold word. rewrite !Z.mod_small by lia. rewrite sub_zero by lia. eapply wr_zc; exact R.
Qed.
Lemma sim_zero32 d : sim (ALUrr Xor W32 d d) (L.Zero32 (gn d)).
Proof.
  begin. finish_update H. cbn [writes_result width_bits]; pows. rewrite Z.lxor_nilpotent. cbn [Z.modulo Z.eqb].
  change (0 mod 2^32) with 0. cbn [Z.eqb].
  eapply (wr_zc (set s (gn d) 0)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_and32 d r : sim (ALUrr And W32 d r) (L.And32 (gn d) (gn r)).
Proof.
  begin. finish_update H. cbn [writes_result width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  eapply (wr_zc (set s (gn d) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_or32 d r : sim (ALUrr Or W32 d r) (L.Or32 (gn d) (gn r)).
Proof.
  begin. finish_update H. cbn [writes_result width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  eapply (wr_zc (set s (gn d) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_and8 d r : sim (ALUrr8 And d r) (L.And8 (gn d) (gn r)).
Proof.
  begin. finish_update H. cbn [writes_result]; pows. rewrite !(rd_reg _ _ _ _ W R).
  change (2^8) with 256. rewrite <- (land_mod _ _ 8) by lia. change (2^8) with 256.
  eapply (wr_zc (L.low_byte s (gn d) _)), wr_low; [exact W|reflexivity|exact R].
Qed.

Lemma sim_cmpimm d imm e : sim (ALUri Cmp W64 d imm e) (L.CompareImm (gn d) (word imm)).
Proof.
  begin. finish_update H. cbn [writes_result width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  pose proof (proj1 W (gn d)) as D. unfold word64 in D. pose proof (w64_range imm) as I.
  unfold word. change (imm mod 2^64) with (w64 imm). rewrite (Z.mod_small (regs s (gn d))) by lia.
  rewrite sub_zero by lia. eapply wr_zc; exact R.
Qed.
Lemma sim_cmp32 d imm e k : k mod 2^32 = imm mod 2^32 ->
  sim (ALUri Cmp W32 d imm e) (L.Compare32 (gn d) k).
Proof.
  intro K. begin. finish_update H. cbn [writes_result width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R), K.
  rewrite sub_zero by (apply Z.mod_pos_bound; reflexivity). eapply wr_zc; exact R.
Qed.
Lemma sim_sub64 d imm e : sim (ALUri Sub W64 d imm e) (L.Sub64 (gn d) imm).
Proof.
  begin. finish_update H. cbn [writes_result width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  eapply (wr_zc (set s (gn d) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_add w d imm e : sim (ALUri Add w d imm e)
  (match w with W64 => L.Add64 | W32 => L.Add32 end (gn d) imm).
Proof.
  destruct w; begin; finish_update H; cbn [writes_result width_bits]; pows;
    rewrite !(rd_reg _ _ _ _ W R);
    eapply (wr_zc (set s (gn d) _)), wr_reg; [reflexivity|exact R|reflexivity|exact R].
Qed.
Lemma sim_andimm d imm e : sim (ALUri And W64 d imm e) (L.AndImmediate (gn d) imm).
Proof.
  begin. finish_update H. cbn [writes_result width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  eapply (wr_zc (set s (gn d) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_cmpmem a imm e x : laddr 1 a = Some x -> sim (ALUmi Cmp W64 a imm e) (L.CompareMemImm x imm).
Proof.
  intro A. begin. finish_update H. cbn [writes_result width_bits]; pows.
  rewrite (rd_ea _ _ _ _ W R _ _ _ _ A), (rd_load _ _ _ _ W R).
  pose proof (read_word_bound (LinkedCalls.mem s) (L.effective s x) (proj2 (proj2 W))) as B.
  unfold word64 in B. pose proof (w64_range imm) as I. unfold word in *.
  change (read_le 8) with read_word. rewrite (Z.mod_small (read_word _ _)) by lia.
  rewrite sub_zero by lia. eapply wr_zc; exact R.
Qed.
Lemma sim_test64 r : sim (TESTrr W64 r r) (L.Test (gn r)).
Proof.
  begin. finish_update H. cbn [width_bits]; pows. rewrite Z.land_diag, !(rd_reg _ _ _ _ W R).
  eapply wr_zc; exact R.
Qed.
Lemma sim_test32 r : sim (TESTrr W32 r r) (L.Test32 (gn r)).
Proof.
  begin. finish_update H. cbn [width_bits]; pows. rewrite Z.land_diag, !(rd_reg _ _ _ _ W R).
  eapply wr_zc; exact R.
Qed.

(* INC and DEC leave the carry flag as it was. *)
Lemma sim_inc64 r : sim (INC W64 r) (L.Inc (gn r)).
Proof.
  begin. finish_update H. cbn [width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  eapply (wr_zf (set s (gn r) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_inc32 r : sim (INC W32 r) (L.Inc32 (gn r)).
Proof.
  begin. finish_update H. cbn [width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  eapply (wr_zf (set s (gn r) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_dec32 r : sim (DEC W32 r) (L.Dec32 (gn r)).
Proof.
  begin. finish_update H. cbn [width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  eapply (wr_zf (set s (gn r) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_not32 r : sim (NOT W32 r) (L.Not32 (gn r)).
Proof. begin. finish_update H. cbn [width_bits]; pows. rewrite (rd_reg _ _ _ _ W R). now apply wr_reg. Qed.

Lemma sim_shl32 r count : sim (SHIFT true W32 r count) (L.Shl32 (gn r) count).
Proof.
  begin. cbn [exec]. unfold exec. cbn [width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  change (2^32) with 4294967296 in *. unfold trunc. change (2^32) with 4294967296.
  destruct (count mod 32 =? 0); injection H as <- <-;
    (eexists; split; [reflexivity|split; [|finish_pc]]); apply wr_pc.
  - now apply wr_reg.
  - eapply (wr_zc (set s (gn r) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_shr32 r count : sim (SHIFT false W32 r count) (L.Shr32 (gn r) count).
Proof.
  begin. unfold exec. cbn [width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  change (2^32) with 4294967296 in *. unfold trunc. change (2^32) with 4294967296.
  destruct (count mod 32 =? 0); injection H as <- <-;
    (eexists; split; [reflexivity|split; [|finish_pc]]); apply wr_pc.
  - now apply wr_reg.
  - eapply (wr_zc (set s (gn r) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_shr1 : sim (SHR1 W32 RAX) L.ShrEax.
Proof.
  begin. finish_update H. cbn [width_bits]; pows. rewrite !(rd_reg _ _ _ _ W R).
  eapply (wr_zc (set s (gn RAX) _)), wr_reg; [reflexivity|exact R].
Qed.
Lemma sim_cmovb d r : sim (CMOV CondB W64 d r) (L.MoveBelow (gn d) (gn r)).
Proof.
  begin. unfold exec. cbn [holds width_bits].
  destruct carry as [b|] eqn:C; [|discriminate]. rewrite (rd_cf _ _ _ _ R _ eq_refl).
  cbn [option_map] in H. injection H as <- <-.
  destruct b; (eexists; split; [reflexivity|split; [|finish_pc]]); apply wr_pc.
  - apply wr_reg; [|exact R]. rewrite (rd_reg _ _ _ _ W R). exact (w64_idem _).
  - apply wr_same; [|exact R]. transitivity (w64 (reg c d)); [exact (w64_idem _)|apply w64_small, reg_range].
Qed.
Lemma sim_setne d : sim (SETCC CondNE d) (L.SetNotEqual (gn d)).
Proof.
  begin. unfold exec. cbn [holds].
  destruct (flag s) as [z|] eqn:F; [|discriminate]. rewrite (rd_zf _ _ _ _ R _ F).
  cbn [option_map] in *. injection H as <- <-.
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc. now apply wr_low.
Qed.

(* Stack. *)
Lemma sim_push r : sim (PUSH r) (L.SaveG (gn r)).
Proof.
  begin. unfold caller_step, caller_stores, apply_stack, stack_step, push_words in H.
  cbn [snd result_regs result_mem] in H. injection H as <- <-.
  unfold exec. rewrite (rd_reg _ _ _ _ W R RSP). logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split; [|finish_pc]]. apply wr_pc.
  change (related (set (with_words s (regs s)
            (write_bytes (LinkedCalls.mem s) (word (regs s 4%nat - 8)) 8 (word_byte (regs s (gn r)))))
            (gn RSP) (word (regs s 4%nat - 8))) carry ks
          (set_reg (with_mem c (write_mem (mem c) (w64 (regs s (gn RSP) - 8)) (Z.of_nat 8)
                                 (byte_of (reg c r)))) RSP (w64 (regs s (gn RSP) - 8)))).
  rewrite ?(rd_reg _ _ _ _ W R). apply wr_reg; [reflexivity|]. now apply wr_mem.
Qed.
Lemma sim_pop r : sim (POP r) (L.RestoreG (gn r)).
Proof.
  begin. finish_update H. unfold pop, apply_stack, stack_step, stack_top, advance_rsp.
  cbn [result_regs result_mem].
  change (related (set (set s (gn RSP) (word (regs s 4%nat + 8))) (gn r)
            (read_word (LinkedCalls.mem s) (word (regs s 4%nat)))) carry ks
          (set_reg (set_reg c RSP (w64 (reg c RSP + 8))) r (load 8 c (reg c RSP)))).
  rewrite (rd_load _ _ _ _ W R), !(rd_reg _ _ _ _ W R).
  apply wr_reg; [|apply wr_reg; [reflexivity|exact R]].
  f_equal. change (read_le 8) with read_word. f_equal. symmetry. apply w64_small, (proj1 W).
Qed.

(* Control transfer. *)
Lemma sim_call rel : sim (CALL rel) (L.CallRelative rel).
Proof.
  begin. unfold push, push_words in H. injection H as <- <-.
  unfold exec. rewrite (rd_reg _ _ _ _ W R RSP). logged_store Safe. cbn [option_map].
  eexists; split; [reflexivity|split].
  - apply wr_pc.
    change (related (set (with_words s (regs s)
              (write_bytes (LinkedCalls.mem s) (word (regs s 4%nat - 8)) 8
                 (word_byte (o + (off + Z.of_nat n)))))
              (gn RSP) (word (regs s 4%nat - 8))) carry ks
            (set_reg (with_mem c (write_mem (mem c) (w64 (regs s (gn RSP) - 8)) (Z.of_nat 8)
                                   (byte_of (o + (off + Z.of_nat n))))) RSP (w64 (regs s (gn RSP) - 8)))).
    rewrite ?(rd_reg _ _ _ _ W R). apply wr_reg; [reflexivity|]. now apply wr_mem.
  - cbn [pc with_pc at_loc L.loc].
    replace (o + (word (o + (off + Z.of_nat n + rel)) - o)) with (word (o + (off + Z.of_nat n + rel))) by ring.
    transitivity (w64 (o + (off + Z.of_nat n + rel))); [f_equal; ring|symmetry; exact (w64_idem _)].
Qed.
Lemma sim_ret : sim RET L.Ret.
Proof.
  begin. unfold caller_step, apply_stack, stack_step, stack_top, advance_rsp in H.
  cbn [target_ip result_regs result_mem] in H. injection H as <- <-.
  eexists; split; [reflexivity|split].
  - apply wr_pc.
    change (related (set s (gn RSP) (word (regs s 4%nat + 8))) carry ks
              (set_reg c RSP (w64 (reg c RSP + 8)))).
    rewrite !(rd_reg _ _ _ _ W R). now apply wr_reg.
  - cbn [pc with_pc at_loc L.loc]. rewrite (rd_load _ _ _ _ W R), (rd_reg _ _ _ _ W R).
    unfold word. change (read_le 8) with read_word. change (gn RSP) with 4%nat.
    rewrite (Z.mod_small (regs s 4%nat)) by apply (proj1 W). symmetry. apply w64_idem.
Qed.
Lemma sim_jmp short rel : sim (JMP short rel) (L.Jump rel).
Proof. begin. injection H as <- <-. eexists; split; [reflexivity|split; [now apply wr_pc|finish_pc]]. Qed.
Lemma sim_jcc k short rel : sim (JCC k short rel) (L.Branch k rel).
Proof.
  begin. unfold exec.
  assert (E : forall b, L.eval_condition k (flag s) carry = Some b -> holds k c = Some b).
  { intros b. destruct k; cbn [L.eval_condition holds].
    - intro C. exact (rd_cf _ _ _ _ R _ C).
    - destruct carry as [x|] eqn:C; [|discriminate]. cbn [option_map]. intro X.
      now rewrite (rd_cf _ _ _ _ R _ eq_refl).
    - intro Z. exact (rd_zf _ _ _ _ R _ Z).
    - destruct (flag s) as [x|] eqn:F; [|discriminate]. cbn [option_map]. intro X.
      now rewrite (rd_zf _ _ _ _ R _ F).
    - destruct (flag s) as [x|] eqn:F; [|discriminate]. destruct carry as [y|] eqn:C; [|discriminate].
      intro X. now rewrite (rd_zf _ _ _ _ R _ F), (rd_cf _ _ _ _ R _ eq_refl). }
  destruct (L.eval_condition k (flag s) carry) as [b|]; [|discriminate].
  rewrite (E b eq_refl). cbn [option_map] in *. injection H as <- <-.
  eexists; split; [reflexivity|split; [now apply wr_pc|]].
  destruct b; finish_pc.
Qed.
