(* The block interpreters for masked vectors and for predicates.

   [MaskedResult.execute] and [PredicateBlock.execute] compare memory at the
   instruction pointer with the bytes their own assembler produces for a
   list of operations and then evaluate the list. The assembler emits the
   core encoding of each operation's core instruction, which the core
   decoder reads back, so each operation is one step of the core machine. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.MemoryGeometry.
From Machine Require sym.assembly.ProgramLayout sym.assembly.VectorMoves sym.cursors.ScalarBytes sym.cursors.MappedFetch
  sym.cursors.LinkedRun sym.masks.MaskTransfer sym.masks.MaskedWords sym.masks.MaskedResult
  sym.masks.PredicateBlock.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics RoundTrip Program.
From Machine.core.theory Require LocatedBlock.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.cursors.ScalarSim sym.cursors.VectorSim sym.cursors.FetchSim sym.masks.MaskSim.
From Machine Require sym.masks.MaskedWordsSim.
Import ListNotations.
Local Open Scope Z_scope.

Module MR := MaskedResult.
Module MW := MaskedWords.
Module PB := PredicateBlock.

Ltac bools := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [? ?]
  | |- (_ && _)%bool = true => apply andb_true_iff; split
  end.
Ltac nat_lt := repeat match goal with H : (_ <? _)%nat = true |- _ => apply Nat.ltb_lt in H end.

Section Policy.
Variable pol : State.policy.

(* [op] evaluated by the interpreter is matched by [i] on the core. *)
Definition msim (next : Z) (i : instr) (op : MR.op) : Prop :=
  forall origin s carry ks c t kt,
  well_formed s -> related s carry ks c ->
  MR.step origin s ks op = Some (t, kt) ->
  exists c', exec pol i (origin + next) c = Some c' /\
    related t carry kt c' /\ pc c' = origin + next.

Lemma mask_ext n (f g : nat -> bool) :
  (forall j, (j < n)%nat -> (j < 64)%nat -> g j = f j) ->
  forall j, (j <? 64)%nat && ((j <? n)%nat && g j) = (j <? 64)%nat && ((j <? n)%nat && f j).
Proof.
  intros E j. destruct (Nat.ltb_spec j 64); [|reflexivity].
  destruct (Nat.ltb_spec j n); [|reflexivity]. cbn [andb]. now apply E.
Qed.

Lemma word_of_bytes_read (f : nat -> Z) (m : Z -> Z) :
  (forall i, (i < 8)%nat -> f i = m (Z.of_nat i)) -> word_of_bytes f = read_word m 0.
Proof.
  intro E. unfold word_of_bytes, read_word. cbn [seq map le_value read_le].
  rewrite !E by lia. reflexivity.
Qed.

Ltac mbegin := intros origin s carry ks c t kt W R H; cbn [MR.step] in H.
Ltac mdone H :=
  injection H as <- <-; eexists; split; [reflexivity|split; [|reflexivity]]; apply wr_pc.
Ltac mmask R := unfold MR.set_mask; apply wr_mask; [|exact R]; apply mask_ext.
Ltac mvec R := unfold MR.merge, L.vector_dest; apply wr_vec; [|exact R].

(* Opmask instructions. *)
Lemma msim_invert next d a : msim next (KNOTW d a) (MR.Invert d a).
Proof. mbegin. mdone H. mmask R. intros j _ J. now rewrite (rd_k _ _ _ _ _ _ R J). Qed.
Lemma msim_xor next d a b : msim next (KBIN KXOR d a b) (MR.Exclusive d a b).
Proof. mbegin. mdone H. mmask R. intros j _ J. cbv beta iota. now rewrite !(rd_k _ _ _ _ _ _ R J). Qed.
Lemma msim_xnor next d a b : msim next (KBIN KXNOR d a b) (MR.XnorWord d a b).
Proof. mbegin. mdone H. mmask R. intros j _ J. cbv beta iota. now rewrite !(rd_k _ _ _ _ _ _ R J). Qed.
Lemma msim_and next d a b : msim next (KBIN KAND d a b) (MR.AndWord d a b).
Proof. mbegin. mdone H. mmask R. intros j _ J. cbv beta iota. now rewrite !(rd_k _ _ _ _ _ _ R J). Qed.
Lemma msim_fromgpr next k r : msim next (KMOVWkr k r) (MR.FromGpr k (gn r)).
Proof. mbegin. mdone H. mmask R. intros j _ _. now rewrite (rd_reg _ _ _ _ W R). Qed.

(* Tests that write an opmask. *)
Lemma msim_testbcst next k a rel :
  msim next (VPTESTMQ k a (VBcst (RipRel rel))) (MR.TestBroadcast k a (next + rel)).
Proof.
  mbegin. mdone H. mmask R. intros j J _. cbn [vsrc_value ea tuple].
  rewrite (rd_vec _ _ _ _ W R) by exact J. rewrite (rd_word _ _ _ _ W R).
  unfold word, w64. now rewrite Z.add_assoc.
Qed.
Lemma msim_testq next k a b : msim next (VPTESTMQ k a (VReg b)) (MR.TestQ k a b).
Proof.
  mbegin. mdone H. mmask R. intros j J _. cbn [vsrc_value].
  now rewrite !(rd_vec _ _ _ _ W R) by exact J.
Qed.
Lemma msim_testb next k a b : msim next (VPTESTMB k a b) (MR.TestBytes k a b).
Proof.
  mbegin. mdone H. mmask R. intros j J _. cbv zeta.
  assert (Q : (j / 8 < 8)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  now rewrite !(rd_vec _ _ _ _ W R) by exact Q.
Qed.

(* Masked loads and arithmetic. *)
Ltac mmerge W R J :=
  unfold masked, enabled; rewrite (rd_k _ _ _ _ _ _ R) by lia;
  match goal with |- context [((?k =? 0)%nat || ?b)%bool] => destruct ((k =? 0)%nat || b)%bool end;
  [|now rewrite (rd_vec _ _ _ _ W R) by exact J].

Lemma msim_loadrow next d k b dd :
  msim next (VMOV true d k false (VMem (Mem b None dd)))
       (MR.LoadRow d k (gn b) (disp_value 64 dd)).
Proof.
  mbegin. unfold exec. cbn [tuple andb]. rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R).
  destruct (word (regs s (gn b) + disp_value 64 dd) mod 64 =? 0); [|discriminate].
  cbn [negb]. mdone H. mvec R. intros j J. mmerge W R J.
  now rewrite (rd_vload _ _ _ _ W R).
Qed.
Lemma msim_zerorow next d k b dd : (k =? 0)%nat = false ->
  msim next (VMOV false d k true (VMem (Mem b None dd)))
       (MR.ZeroRow d k (gn b) (disp_value 64 dd)).
Proof.
  intro K. mbegin. unfold exec. cbn [tuple andb]. rewrite (rd_ea_base _ _ _ _ _ _ _ _ W R).
  mdone H. mvec R. intros j J. unfold masked, enabled. rewrite K, (rd_k _ _ _ _ _ _ R) by lia.
  cbn [orb]. destruct (ks k j); [|reflexivity]. now rewrite (rd_vload _ _ _ _ W R).
Qed.
Lemma msim_sub next d k a b : msim next (VBIN VPSUBQ d k false a (VReg b)) (MR.Subtract d k a b).
Proof.
  mbegin. mdone H. mvec R. intros j J. mmerge W R J.
  cbn [vbin_lane vsrc_value]. rewrite !(rd_vec _ _ _ _ W R) by exact J.
  unfold Bits.vpsubq. now rewrite low64_w64, w64_idem.
Qed.
Lemma msim_add next d k a b : msim next (VBIN VPADDQ d k false a (VReg b)) (MR.AddQ d k a b).
Proof.
  mbegin. mdone H. mvec R. intros j J. mmerge W R J.
  cbn [vbin_lane vsrc_value]. rewrite !(rd_vec _ _ _ _ W R) by exact J.
  unfold Bits.vpaddq. now rewrite low64_w64, w64_idem.
Qed.
Lemma msim_gather next d k index disp :
  msim next (VPGATHERQQ d k index disp) (MR.GatherQ d k index disp).
Proof.
  mbegin. mdone H. apply wr_mask; [reflexivity|]. mvec R. intros j J.
  mmerge W R J.
  now rewrite (rd_word _ _ _ _ W R), (rd_vec _ _ _ _ W R) by exact J.
Qed.

(* Unmasked vector results. *)
Lemma msim_bcast next d r : msim next (VPBROADCASTQr d r) (MR.BroadcastGpr d (gn r)).
Proof. mbegin. mdone H. mvec R. intros j _. now rewrite (rd_reg _ _ _ _ W R). Qed.
Lemma msim_widenw next d rel : msim next (VPMOVZXWQ d (RipRel rel)) (MR.WidenWords d (next + rel)).
Proof.
  mbegin. mdone H. mvec R. intros j _. cbn [ea]. rewrite (rd_load _ _ _ _ W R).
  unfold word, w64. now rewrite Z.add_assoc.
Qed.
Lemma msim_widenb next d b dd :
  msim next (VPMOVZXBQ d (Mem b None dd)) (MR.WidenBytes d (gn b) (disp_value 8 dd)).
Proof.
  mbegin. mdone H. mvec R. intros j _. cbn [tuple].
  now rewrite (rd_mem _ _ _ _ W R), (rd_ea_base _ _ _ _ _ _ _ _ W R).
Qed.
Lemma msim_maskbytes next d k : msim next (VPMOVM2B d k) (MR.MaskBytes d k).
Proof.
  mbegin. mdone H. mvec R. intros j J. f_equal. unfold MR.mask_qword.
  apply word_of_bytes_read. intros i I. cbv beta.
  now rewrite Nat2Z.id, (rd_k _ _ _ _ _ _ R) by lia.
Qed.
Lemma msim_absbytes next d a : msim next (VPABSB d a) (MR.AbsBytes d a).
Proof.
  mbegin. mdone H. mvec R. intros j J. f_equal. unfold MR.abs_qword.
  apply word_of_bytes_read. intros i I. cbv beta.
  now rewrite (rd_vec _ _ _ _ W R) by exact J.
Qed.
Lemma msim_lowq next d b dd :
  msim next (VMOVQload d (Mem b None dd)) (MR.LoadLowQ d (gn b) (disp_value 1 dd)).
Proof.
  mbegin. mdone H. mvec R. intros j _. cbn [tuple]. destruct (j =? 0)%nat; [|reflexivity].
  now rewrite (rd_word _ _ _ _ W R), (rd_ea_base _ _ _ _ _ _ _ _ W R).
Qed.
Lemma msim_andn next d a b : msim next (VPANDNx d a b) (MR.AndNotXmm d a b).
Proof.
  mbegin. mdone H. mvec R. intros j J. destruct (j <? 2)%nat; [|reflexivity].
  now rewrite !(rd_vec _ _ _ _ W R) by exact J.
Qed.

(* Each operation as the core instruction its bytes encode. *)
Lemma test_len d a x : length (encode (MR.test_rip d a x)) = 10%nat.
Proof. reflexivity. Qed.
Lemma widen_len d x : length (encode (MR.widen_rip d x)) = 10%nat.
Proof. reflexivity. Qed.

Lemma core_at_valid pc op : MR.valid pc op = true -> valid (MR.core_at pc op) = true.
Proof.
  destruct op; cbn [MR.valid MR.core_at]; intro V;
  unfold MR.rip_instr, MR.test_rip, MR.widen_rip, MaskedWords.relative, VectorMoves.core_mem in *;
  cbn [valid valid_vsrc valid_addr k_ok zmm_ok xmm_ok andb negb]; bools;
  try assumption; try reflexivity; try (apply valid_disp_for; assumption);
  try (rewrite ?test_len, ?widen_len in *; assumption);
  nat_lt; first [ apply Nat.ltb_lt; lia | apply negb_true_iff, Nat.eqb_neq; lia
                | apply negb_true_iff in H1; exact H1 | idtac ].
Qed.

Lemma core_at_sim pc op : MR.valid pc op = true ->
  msim (pc + Z.of_nat (length (MR.encode pc op))) (MR.core_at pc op) op.
Proof.
  intro V. unfold MR.encode. destruct op; cbn [MR.core_at]; cbn [MR.valid] in V; bools; nat_lt.
  - apply msim_invert.
  - apply msim_xor.
  - pose proof (msim_fromgpr (pc + Z.of_nat (length (encode (KMOVWkr d (ProgramLayout.gpr_nat r)))))
                  d (ProgramLayout.gpr_nat r)) as M.
    rewrite gn_gpr_nat in M by lia. exact M.
  - unfold MR.rip_instr. rewrite !test_len. unfold MR.test_rip. change (Z.of_nat 10) with 10.
    pose proof (msim_testbcst (pc + 10) d a (target - (pc + 10))) as M.
    replace (pc + 10 + (target - (pc + 10))) with target in M by ring. exact M.
  - unfold VectorMoves.core_mem. pose proof (msim_loadrow (pc + Z.of_nat (length (encode
      (VMOV true d k false (VMem (Mem (ProgramLayout.gpr_nat base) None
        (Encode.disp_for 64 (ProgramLayout.gpr_nat base) offset))))))) d k (ProgramLayout.gpr_nat base)
      (Encode.disp_for 64 (ProgramLayout.gpr_nat base) offset)) as M.
    rewrite gn_gpr_nat, disp_value_for in M by lia. exact M.
  - apply msim_sub.
  - pose proof (msim_bcast (pc + Z.of_nat (length (encode (VPBROADCASTQr d (ProgramLayout.gpr_nat r)))))
                  d (ProgramLayout.gpr_nat r)) as M.
    rewrite gn_gpr_nat in M by lia. exact M.
  - unfold MR.rip_instr. rewrite !widen_len. unfold MR.widen_rip. change (Z.of_nat 10) with 10.
    pose proof (msim_widenw (pc + 10) d (target - (pc + 10))) as M.
    replace (pc + 10 + (target - (pc + 10))) with target in M by ring. exact M.
  - apply msim_add.
  - apply msim_maskbytes.
  - apply msim_absbytes.
  - unfold VectorMoves.core_mem. pose proof (msim_widenb (pc + Z.of_nat (length (encode
      (VPMOVZXBQ d (Mem (ProgramLayout.gpr_nat base) None
        (Encode.disp_for 8 (ProgramLayout.gpr_nat base) disp)))))) d (ProgramLayout.gpr_nat base)
      (Encode.disp_for 8 (ProgramLayout.gpr_nat base) disp)) as M.
    rewrite gn_gpr_nat, disp_value_for in M by lia. exact M.
  - apply msim_testq.
  - unfold VectorMoves.core_mem. pose proof (msim_zerorow (pc + Z.of_nat (length (encode
      (VMOV false d k true (VMem (Mem (ProgramLayout.gpr_nat base) None
        (Encode.disp_for 64 (ProgramLayout.gpr_nat base) disp))))))) d k (ProgramLayout.gpr_nat base)
      (Encode.disp_for 64 (ProgramLayout.gpr_nat base) disp) ltac:(apply Nat.eqb_neq; lia)) as M.
    rewrite gn_gpr_nat, disp_value_for in M by lia. exact M.
  - apply msim_xnor.
  - apply msim_gather.
  - apply msim_and.
  - unfold VectorMoves.core_mem. pose proof (msim_lowq (pc + Z.of_nat (length (encode
      (VMOVQload d (Mem (ProgramLayout.gpr_nat base) None
        (Encode.disp_for 1 (ProgramLayout.gpr_nat base) disp)))))) d (ProgramLayout.gpr_nat base)
      (Encode.disp_for 1 (ProgramLayout.gpr_nat base) disp)) as M.
    rewrite gn_gpr_nat, disp_value_for in M by lia. exact M.
  - apply msim_andn.
  - apply msim_testb.
Qed.

(* One operation leaves memory alone and keeps the state well formed. *)
Lemma step_stable origin s ks op t kt : MR.step origin s ks op = Some (t, kt) ->
  LinkedCalls.mem t = LinkedCalls.mem s /\ (well_formed s -> well_formed t).
Proof.
  intro S. assert (E : MR.evaluate origin s ks [op] = Some (t, kt))
    by (cbn [MR.evaluate]; rewrite S; reflexivity).
  destruct (MR.stable _ _ _ _ _ _ E) as [_ [M [_ W]]]. split; assumption.
Qed.

(* Both evaluators use the same address-dependent assembly and fetched-run
   induction. Each supplies its successful single-operation refinement. *)
Lemma assembled_sim origin : forall ops base s carry ks c t kt bytes,
  MR.assemble base ops = Some bytes ->
  MappedFetch.mapped (LinkedCalls.mem s) (origin + base) bytes ->
  fits64 (origin + base) (Z.of_nat (length bytes)) ->
  well_formed s -> related s carry ks c -> rip c = w64 (origin + base) ->
  MR.evaluate origin s ks ops = Some (t, kt) ->
  exists c', run pol (length ops) c = Some c' /\ related t carry kt c' /\
    rip c' = w64 (origin + base + Z.of_nat (length bytes)).
Proof.
 intros ops base s carry ks c t kt bytes Asm Map [Lo Hi] W R PC Ev.
 set (eval:=fun ops (m out:cpu*MaskTransfer.bank)=>MR.evaluate origin (fst m) (snd m) ops=Some out).
 set (update:=fun op (m out:cpu*MaskTransfer.bank)=>MR.step origin (fst m) (snd m) op=Some out).
 set (tracks:=fun (m:cpu*MaskTransfer.bank) u=>well_formed (fst m) /\ related (fst m) carry (snd m) u).
 assert (Sound:exists u,run pol (length ops) c=Some u /\ tracks (t,kt) u /\
     rip u=w64(origin+base+Z.of_nat(length bytes))).
 { unshelve eapply (LocatedBlock.run_block MR.valid MR.encode eval update tracks pol origin
       _ _ _ ops base bytes (s,ks) (t,kt) c Asm Ev (conj W R));try assumption.
   4:{ exact (rd_image W R Map). }
   - intros [m k] out E;injection E;auto.
   - intros op xs [m k] out E;unfold eval in E;cbn [fst snd MR.evaluate] in E.
     destruct (MR.step origin m k op) as [[u l]|] eqn:One;[|discriminate]. exists (u,l);exact (conj One E).
   - intros loc op [m k] [u l] start Good One [Words Track].
     destruct (core_at_sim loc op Good origin m carry k start u l Words Track One) as [v [Exec [U At]]].
     destruct (step_stable _ _ _ _ _ _ One) as [Mem NextW].
     exists (MR.core_at loc op),v;split;[now apply core_at_valid|split;[reflexivity|split;[exact Exec|split;[exact At|]]]].
     split;[intro x;rewrite (rel_mem _ _ _ _ U),Mem;apply eq_sym,(rel_mem _ _ _ _ Track)|exact (conj (NextW Words) U)]. }
 destruct Sound as [u [Run [[_ End] At]]];exists u;auto.
Qed.

(* Lift a simulation into a byte-checked cursor. This deals once with the
   concrete memory check, fallthrough address and incoming carry flag. *)
Lemma cursor_sim n p q out c encoded (ev:option (cpu*MaskTransfer.bank)) :
 LinkedRun.checked_block p encoded ev=Some(q,out) ->
 (forall bytes u, encoded=Some bytes -> ev=Some(u,out) ->
   MappedFetch.mapped (LinkedCalls.mem(LinkedRun.machine p)) (LinkedRun.ip p) bytes ->
   fits64 (LinkedRun.ip p) (Z.of_nat(length bytes)) ->
   exists t, run pol n c=Some t /\ related u (LinkedRun.carry p) out t /\
             rip t=w64 (LinkedRun.ip p+Z.of_nat(length bytes))) ->
 exists t,run pol n c=Some t /\ related (LinkedRun.machine q) (LinkedRun.carry q) out t /\
          rip t=w64 (LinkedRun.ip q).
Proof.
 destruct encoded as [bytes|];[|discriminate]. intros X Body.
 pose proof (LinkedRun.checked_fits _ _ _ _ _ X) as Fit.
 destruct (LinkedRun.checked_inv _ _ _ _ _ X) as [u [Eval [Map ->]]].
 destruct (Body bytes u eq_refl Eval Map Fit) as [t [Run [End At]]].
 exists t;split;[exact Run|split;[exact End|]]. cbn [LinkedRun.ip];now rewrite w64_idem.
Qed.

(* Predicate evaluation projects the full masked-word interpreter. Reuse its
   linked execution for comparisons and unions, including high opmask bits. *)
Lemma passembled_sim origin s carry ops base ks c kt code :
  MW.assemble base ops=Some code ->
  MappedFetch.mapped (LinkedCalls.mem s) (origin+base) code ->
  fits64 (origin+base) (Z.of_nat(length code)) ->
  well_formed s -> related s carry ks c -> rip c=w64(origin+base) ->
  PB.evaluate origin s ks ops=Some kt ->
  exists t, run pol (length ops) c=Some t /\ related s carry kt t /\
    rip t=w64(origin+base+Z.of_nat(length code)).
Proof.
 intros Asm Map Fit WF Rel PC Ev.
 assert (Loaded:loaded c (origin+base) code).
 { exact (rd_image WF Rel Map). }
 destruct (MaskedWordsSim.execute_sim _ _ _ _ _ _ _ _ pol Asm Loaded Fit PC WF Rel)
   as (t & Run & [Mem [ZF [CF G]]] & At & [Vec Mask Acc]).
 exists t;split;[exact Run|split;[constructor|exact At]].
 - intros g;destruct (gpr_eqb g RAX) eqn:AX.
   + apply gpr_eqb_eq in AX;subst g;rewrite (Acc O),(proj1(proj2(PB.lanes _ _ _ _ _ O Ev)));symmetry;apply w64_small,(proj1 WF).
   + rewrite G by (intro Eq;subst;discriminate);apply (rel_reg _ _ _ _ Rel).
 - intros z j J;rewrite (Vec _ _ J),(proj1(PB.lanes _ _ _ _ _ j Ev));symmetry;apply w64_small,(proj1(proj2 WF)),J.
 - rewrite ZF;apply (rel_zf _ _ _ _ Rel).
 - rewrite CF;apply (rel_cf _ _ _ _ Rel).
 - intro x;unfold byte;rewrite Mem;apply (rel_mem _ _ _ _ Rel).
 - intros k j;destruct (Nat.ltb_spec j 64) as [J|J].
   + rewrite (Mask _ _ J);apply (proj2(proj2(PB.lanes _ _ _ _ _ j Ev))).
   + unfold kbit;now rewrite (proj2(Nat.ltb_ge _ _) J).
Qed.

Corollary masked_block_sim origin ops p ks q ks' c :
  MR.execute origin ops p ks = Some (q, ks') ->
  well_formed (LinkedRun.machine p) ->
  related (LinkedRun.machine p) (LinkedRun.carry p) ks c -> rip c = w64 (LinkedRun.ip p) ->
  exists c', run pol (length ops) c = Some c' /\
    related (LinkedRun.machine q) (LinkedRun.carry q) ks' c' /\ rip c' = w64 (LinkedRun.ip q).
Proof.
 intros X W R PC; eapply cursor_sim; [exact X|].
 intros bytes u Asm Ev Map Fit. set (off:=LinkedRun.ip p-origin) in Asm.
 assert (At:LinkedRun.ip p=origin+off) by (unfold off;lia).
 rewrite At in Map,Fit,PC |- *. eapply assembled_sim;eassumption.
Qed.

Corollary predicate_sim origin ops p ks q ks' c :
  PB.execute origin ops p ks = Some (q, ks') ->
  well_formed (LinkedRun.machine p) ->
  related (LinkedRun.machine p) (LinkedRun.carry p) ks c -> rip c = w64 (LinkedRun.ip p) ->
  exists c', run pol (length ops) c = Some c' /\
    related (LinkedRun.machine q) (LinkedRun.carry q) ks' c' /\ rip c' = w64 (LinkedRun.ip q).
Proof.
 intros X W R PC; eapply cursor_sim; [exact X|].
 intros bytes u Asm Ev Map Fit. set (off:=LinkedRun.ip p-origin) in Asm.
 assert (At:LinkedRun.ip p=origin+off) by (unfold off;lia).
 destruct (PB.evaluate origin (LinkedRun.machine p) ks ops) as [bank|] eqn:E;[|discriminate];injection Ev as <- <-.
 rewrite At in Map,Fit,PC |- *. eapply passembled_sim;eassumption.
Qed.

End Policy.
