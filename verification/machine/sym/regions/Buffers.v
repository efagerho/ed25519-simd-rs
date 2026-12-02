(* Interpret region-relative vector operands on flat core byte memory.
   The caller supplies the current read view and the physical placement of
   permitted rows. Distinct read-only regions may refer to the same bytes. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.regions.Blocks sym.regions.WordBounds sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.ByteExecution.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory BlockWalk.
From Machine Require Import sym.assembly.ScalarFacts sym.regions.Transfers.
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
Proof. intros R B P. apply (pointer_value loc c); [exact R|now rewrite ScalarFacts.index_gpr_nat]. Qed.

Lemma effective_address loc c s g disp a next :
  registers loc (Blocks.gpr c) s -> pointer_at c (gpr_index g) (disp_value 64 disp) = Some a ->
  w64 (address_of loc a) = address_of loc a ->
  ea s 64 next (Mem g None disp) = address_of loc a.
Proof. intros R P A. unfold ea. rewrite Z.add_0_r. now rewrite (pointer_value _ _ _ _ _ _ R P). Qed.

Lemma captured c bases b a : pointer_at c b 0 = Some a -> In b bases ->
  find (fun x => (fst x =? b)%nat) (capture c bases) = Some (b,a).
Proof.
  intro P. induction bases as [|h rest IH]; [intros []|intros [E|I]].
  - subst h. cbn [capture flat_map]. rewrite P. cbn [app find fst]. now rewrite Nat.eqb_refl.
  - cbn [capture flat_map]. destruct (pointer_at c h 0) as [v|] eqn:V; [|now apply IH].
    cbn [app find fst]. destruct (h =? b)%nat eqn:H; [|now apply IH].
    apply Nat.eqb_eq in H. subst h. congruence.
Qed.

Lemma load_base_bound ops b disp : In (b,disp) (load_operands ops) -> (b<16)%nat.
Proof.
  intro L. apply in_flat_map in L as [i [_ L]].
  destruct i; try contradiction;
  match goal with c : vsrc |- _ => destruct c as [x|[g [ix|] d|rel]|m] end; try contradiction;
  destruct L as [[= <- _]|[]]; destruct g; cbn; lia.
Qed.

Lemma kernel_operand loc l c d s ops b delta j :
  registers loc (Blocks.gpr c) s -> addresses loc l -> reads loc l d s ->
  (j<8)%nat ->
  forallb (fun bd => match pointer_at c (fst bd) (snd bd) with
    | Some a => vector_ok l a false | None => false end) (load_operands ops) = true ->
  In (b,delta) (load_operands ops) ->
  Kernel.operand s j b delta =
    effective_load d (capture c (nodup Nat.eq_dec (map fst (load_operands ops)))) j b delta.
Proof.
  intros Reg Addrs Read J All I. pose proof (load_base_bound _ _ _ I) as B.
  apply forallb_forall with (x:=(b,delta)) in All; [|exact I].
  cbn [fst snd] in All. unfold pointer_at in All. destruct (Blocks.gpr c b) as [|a|] eqn:G; try discriminate.
  assert (P : forall k, pointer_at c b k = Some (offset a k)) by (intro; unfold pointer_at; now rewrite G).
  unfold Kernel.operand, effective_load. rewrite (base_value _ _ _ _ _ _ Reg B (P delta)), (Addrs _ _ All).
  rewrite (captured _ _ _ _ (P 0)); [|apply nodup_In; exact (in_map fst _ _ I)].
  destruct a as [r i]. unfold offset. cbn [fst snd]. rewrite Z.add_0_r. now apply Read.
Qed.

Lemma load_row loc c d s dest g disp a pol next :
  registers loc (Blocks.gpr c) s -> lanes d s -> pointer_at c (gpr_index g) (disp_value 64 disp) = Some a ->
  w64 (address_of loc a) = address_of loc a ->
  (forall j, (j<8)%nat -> vload s (address_of loc a) j = Blocks.memory d a j) ->
  let i := VMOV false dest 0 false (VMem (Mem g None disp)) in
  exists t, exec pol i next s = Some t /\ rip t = w64 next /\ Kernel.nonvector s t /\
    lanes (register_write d dest (Blocks.memory d a)) t.
Proof.
  intros R L P A Read. cbn zeta. eexists; split; [reflexivity|]. split; [reflexivity|].
  split; [repeat split; reflexivity|]. intros j z J.
  rewrite lane_with_pc,lane_set_vec. unfold register_write, put; cbn [Blocks.zmm].
  rewrite Nat.eqb_sym. destruct (dest =? z)%nat; [|apply L; exact J].
  change (w64 (vload s (ea s 64 next (Mem g None disp)) j) = Blocks.memory d a j).
  rewrite (effective_address _ _ _ _ _ _ _ R P A).
  rewrite w64_small by apply load8_range. now apply Read.
Qed.

Lemma store_row loc c d s src g disp a pol next :
  registers loc (Blocks.gpr c) s -> lanes d s -> pointer_at c (gpr_index g) (disp_value 64 disp) = Some a ->
  w64 (address_of loc a) = address_of loc a -> permitted pol (address_of loc a) 64 = true ->
  let i := VMOVstore false (Mem g None disp) 0 src in
  exists t, exec pol i next s = Some t /\ rip t = w64 next /\
    (forall g, reg t g = reg s g) /\ zf t = zf s /\ (forall z j, lane t z j = lane s z j) /\ (forall k j, kbit t k j = kbit s k j) /\ cf t = cf s /\
    forall x, byte t x = write_event loc (DataOp (Write src a)) d (byte s) x.
Proof.
  intros R L Ptr A P. cbn zeta.
  set (u := with_mem s (write_mem (mem s) (address_of loc a) 64 (vbytes (lane s src)))).
  exists (with_pc u next). split.
  - change (option_map (fun t => with_pc t next) (store pol s (ea s 64 next (Mem g None disp)) 64 (vbytes (lane s src))) = Some (with_pc u next)).
    rewrite (effective_address _ _ _ _ _ _ _ R Ptr A). unfold store. now rewrite P.
  - repeat split; try reflexivity. intros x. unfold u, byte, with_pc, with_mem, write_event, write_bytes, write_mem.
    cbn [mem]. destruct ((address_of loc a <=? x) && (x <? address_of loc a + 64)) eqn:H; [|reflexivity].
    apply andb_true_iff in H as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
    set (i := x-address_of loc a). assert (0<=i<64) by (unfold i; lia).
    unfold vbytes, vector_byte. rewrite L by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by (apply Z.div_pos; lia); change (i / 8 < 8); apply Z.div_lt_upper_bound; lia).
    unfold byte_of, word_byte. apply Z.mod_mod; lia.
Qed.
