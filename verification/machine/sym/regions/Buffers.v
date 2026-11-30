(* Interpret region-relative vector operands on flat core byte memory.
   The caller supplies the current read view and the physical placement of
   permitted rows. Distinct read-only regions may refer to the same bytes. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.regions.Blocks sym.regions.WordBounds sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.ByteExecution.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory BlockWalk.
From Machine Require Import sym.cursors.Correspond sym.regions.Transfers.
From Machine.sym.assembly Require Kernel.
Import ListNotations.
Local Open Scope Z_scope.

Definition lanes d s := forall j r, (j<8)%nat -> lane s r j = Blocks.zmm d j r.
Definition addresses loc l := forall a w, vector_ok l a w = true ->
  w64 (address_of loc a) = address_of loc a.
Definition reads loc l d s := forall a j, vector_ok l a false = true -> (j<8)%nat ->
  vload s (address_of loc a) j = Blocks.memory d a j.

Lemma flat_load n : forall s flat, (forall x, byte s x = flat x) ->
  forall a, load n s a = State.read_le n flat a.
Proof. intros s flat B a; apply Basics.read_le_ext; intros; apply B. Qed.

Lemma flat_reads loc l d flat s tracked : (forall x, byte s x = flat x) ->
  ByteExecution.vector_reads loc tracked d flat ->
  (forall a, vector_ok l a false = true -> tracked (VectorCell a)) -> reads loc l d s.
Proof.
  intros B R T a j A J. unfold vload. rewrite (flat_load _ _ _ B). apply R; [now apply T|exact J].
Qed.

Lemma base_value loc c s b disp a : registers loc (Blocks.gpr c) s ->
  (b < 16)%nat -> pointer_at c b disp = Some a ->
  w64 (reg s (ProgramLayout.gpr_nat b) + disp) = w64 (address_of loc a).
Proof. intros R B P. apply (pointer_value loc c); [exact R|now rewrite Correspond.gn_gpr_nat]. Qed.

Lemma effective_address loc c s b disp a next :
  registers loc (Blocks.gpr c) s -> (b < 16)%nat -> pointer_at c b disp = Some a ->
  w64 (address_of loc a) = address_of loc a ->
  ea s 64 next (Mem (ProgramLayout.gpr_nat b) None (disp_for 64 (ProgramLayout.gpr_nat b) disp)) =
  address_of loc a.
Proof.
  intros R B P A. unfold ea. rewrite Z.add_0_r, disp_value_for by lia. now rewrite (base_value _ _ _ _ _ _ R B P).
Qed.

Lemma captured c bases b a : pointer_at c b 0 = Some a -> In b bases ->
  find (fun x => (fst x =? b)%nat) (capture c bases) = Some (b,a).
Proof.
  intro P. induction bases as [|h rest IH]; [intros []|intros [E|I]].
  - subst h. cbn [capture flat_map]. rewrite P. cbn [app find fst]. now rewrite Nat.eqb_refl.
  - cbn [capture flat_map]. destruct (pointer_at c h 0) as [v|] eqn:V; [|now apply IH].
    cbn [app find fst]. destruct (h =? b)%nat eqn:H; [|now apply IH].
    apply Nat.eqb_eq in H. subst h. congruence.
Qed.

Lemma load_base_bound ops b disp : forallb encodable ops = true ->
  In (b,disp) (load_operands ops) -> (b<16)%nat.
Proof.
  induction ops as [|[z op] ops IH]; [intros _ []|].
  cbn [forallb]. rewrite andb_true_iff. intros [E Tail].
  cbn [load_operands flat_map snd]. intros L. apply in_app_or in L as [L|L]; [|now apply IH].
  destruct op; try contradiction; destruct L as [Eq|[]]; injection Eq as <- <-;
    cbn [encodable] in E; repeat rewrite andb_true_iff in E;
    apply Nat.ltb_lt; tauto.
Qed.

Lemma kernel_operand loc l c d s ops b delta j :
  registers loc (Blocks.gpr c) s -> addresses loc l -> reads loc l d s ->
  (j<8)%nat -> forallb encodable ops = true ->
  forallb (fun bd => match pointer_at c (fst bd) (snd bd) with
    | Some a => vector_ok l a false | None => false end) (load_operands ops) = true ->
  In (b,delta) (load_operands ops) ->
  Kernel.operand s j b delta =
    effective_load d (capture c (nodup Nat.eq_dec (map fst (load_operands ops)))) j b delta.
Proof.
  intros Reg Addrs Read J Enc All I. pose proof (load_base_bound _ _ _ Enc I) as B.
  apply forallb_forall with (x:=(b,delta)) in All; [|exact I].
  cbn [fst snd] in All. unfold pointer_at in All. destruct (Blocks.gpr c b) as [|a|] eqn:G; try discriminate.
  assert (P : forall k, pointer_at c b k = Some (offset a k)) by (intro; unfold pointer_at; now rewrite G).
  unfold Kernel.operand, effective_load. rewrite (base_value _ _ _ _ _ _ Reg B (P delta)), (Addrs _ _ All).
  rewrite (captured _ _ _ _ (P 0)); [|apply nodup_In; exact (in_map fst _ _ I)].
  destruct a as [r i]. unfold offset. cbn [fst snd]. rewrite Z.add_0_r. now apply Read.
Qed.

Lemma load_row loc c d s dest b delta a pol next :
  registers loc (Blocks.gpr c) s -> lanes d s -> (b<16)%nat -> pointer_at c b delta = Some a ->
  w64 (address_of loc a) = address_of loc a ->
  (forall j, (j<8)%nat -> vload s (address_of loc a) j = Blocks.memory d a j) ->
  let i := VMOV false dest 0 false (VMem (Mem (ProgramLayout.gpr_nat b) None (disp_for 64 (ProgramLayout.gpr_nat b) delta))) in
  exists t, exec pol i next s = Some t /\ rip t = w64 next /\ Kernel.nonvector s t /\
    lanes (register_write d dest (Blocks.memory d a)) t.
Proof.
  intros R L B P A Read. cbn zeta. eexists; split; [reflexivity|]. split; [reflexivity|].
  split; [repeat split; reflexivity|]. intros j z J.
  rewrite lane_with_pc,lane_set_vec. unfold register_write, put; cbn [Blocks.zmm].
  rewrite Nat.eqb_sym. destruct (dest =? z)%nat; [|apply L; exact J].
  change (w64 (vload s (ea s 64 next (Mem (ProgramLayout.gpr_nat b) None (disp_for 64 (ProgramLayout.gpr_nat b) delta))) j) = Blocks.memory d a j).
  rewrite (effective_address _ _ _ _ _ _ _ R B P A).
  rewrite w64_small by apply load8_range. now apply Read.
Qed.

Lemma store_row loc c d s src b delta a pol next :
  registers loc (Blocks.gpr c) s -> lanes d s -> (b<16)%nat -> pointer_at c b delta = Some a ->
  w64 (address_of loc a) = address_of loc a -> permitted pol (address_of loc a) 64 = true ->
  let i := VMOVstore false (Mem (ProgramLayout.gpr_nat b) None (disp_for 64 (ProgramLayout.gpr_nat b) delta)) 0 src in
  exists t, exec pol i next s = Some t /\ rip t = w64 next /\
    gprs t = gprs s /\ zf t = zf s /\ vecs t = vecs s /\ kmasks t = kmasks s /\ cf t = cf s /\
    forall x, byte t x = write_event loc (DataOp (Write src a)) d (byte s) x.
Proof.
  intros R L B Ptr A P. cbn zeta.
  set (u := with_mem s (write_mem (mem s) (address_of loc a) 64 (vbytes (lane s src)))).
  exists (with_pc u next). split.
  - change (option_map (fun t => with_pc t next) (store pol s (ea s 64 next (Mem (ProgramLayout.gpr_nat b) None (disp_for 64 (ProgramLayout.gpr_nat b) delta))) 64 (vbytes (lane s src))) = Some (with_pc u next)).
    rewrite (effective_address _ _ _ _ _ _ _ R B Ptr A). unfold store. now rewrite P.
  - repeat split; try reflexivity. intros x. unfold u, byte, with_pc, with_mem, write_event, write_bytes, write_mem.
    cbn [mem]. destruct ((address_of loc a <=? x) && (x <? address_of loc a + 64)) eqn:H; [|reflexivity].
    apply andb_true_iff in H as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
    set (i := x-address_of loc a). assert (0<=i<64) by (unfold i; lia).
    unfold vbytes, vector_byte. rewrite L by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by (apply Z.div_pos; lia); change (i / 8 < 8); apply Z.div_lt_upper_bound; lia).
    unfold byte_of, word_byte. apply Z.mod_mod; lia.
Qed.
