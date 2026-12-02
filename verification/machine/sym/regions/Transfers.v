(* A tagged return slot denotes eight bytes of the core's live memory.
   Link block terminators to the core, including both sides of a conditional
   jump and the real word read by every POP or RET. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.regions.FlatMemory.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Images.
From Machine Require Import sym.assembly.ScalarFacts.
Import ListNotations.
Local Open Scope Z_scope.

Definition represents loc v x := match v with
  | Int n => x = w64 n | Ptr a => x = w64 (address_of loc a) | Unknown => True end.
Definition registers loc bank s := forall g, represents loc (bank (gpr_index g)) (reg s g).
Definition flags c s := forall b, Blocks.zf c = Some b -> State.zf s = Some b.

Lemma set_register loc bank s g v bits : registers loc bank s -> represents loc v (w64 bits) ->
  registers loc (Instructions.put bank (gpr_index g) v) (set_reg s g bits).
Proof.
  intros R V h. unfold Instructions.put. rewrite index_eqb, reg_set_reg.
  destruct (gpr_eqb h g); [exact V|apply R].
Qed.

Lemma pointer_value loc c s g delta a : registers loc (Blocks.gpr c) s ->
  pointer_at c (gpr_index g) delta = Some a ->
  w64 (reg s g + delta) = w64 (address_of loc a).
Proof.
  intros R. specialize (R g). unfold pointer_at.
  destruct (Blocks.gpr c (gpr_index g)) as [|[r i]|]; try discriminate.
  intros [= <-]. cbn [represents] in R. rewrite R.
  unfold offset, address_of, w64. cbn [fst snd].
  rewrite Z.add_mod_idemp_l by lia. now rewrite Z.add_assoc.
Qed.

(* These are exactly the obligations provided by a byte-level stack trace.
   Only the transfer that actually reads or writes requires a witness. *)
Definition slot_ok loc pol s e := match e with
  | Push a _ => w64 (address_of loc a) = address_of loc a /\
                permitted pol (address_of loc a) 8 = true
  | Pop a pc => w64 (address_of loc a) = address_of loc a /\
                load 8 s (address_of loc a) = w64 (pc_word loc pc)
  | DataOp _ => True end.

Definition stack_bytes loc es s := fold_left (fun flat e => match e with
  | Push a target => write_bytes flat (address_of loc a) 8 (word_byte (pc_word loc target))
  | _ => flat end) es (byte s).

Definition exit_line (e : option instr) := option_map (fun i => (length (encode i), i)) e.
Definition exit_offset next e := next - Z.of_nat (length (exit_bytes e)).
Definition decoded images next e := match exit_line e with
  | None => True | Some ni => fetch images (exit_offset next e) = Some ni end.

Lemma saved_bytes s addr v w : w64 w = w64 v -> forall x,
  byte (with_mem s (write_mem (mem s) addr 8 (byte_of w))) x =
  write_bytes (byte s) addr 8 (word_byte v) x.
Proof.
  intros E x. unfold byte, with_mem, write_mem, write_bytes; cbn [mem].
  destruct ((addr <=? x) && (x <? addr + 8)) eqn:X; [|reflexivity].
  apply andb_true_iff in X as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B.
  change (byte_of w (x-addr) mod 256 = byte_of v (x-addr)).
  rewrite <- (byte_of_w64 w), <- (byte_of_w64 v), E by lia.
  unfold byte_of. apply Z.mod_mod; lia.
Qed.

Section Exit.
Variables (loc : placement) (images : list image) (pol : policy) (s : State.state).
Hypothesis Im : images_ok (code_base loc) images s.

Lemma one_step next e n i t : exit_line e = Some (n,i) ->
  rip s = w64 (code_base loc + exit_offset next e) -> decoded images next e ->
  exec pol i (code_base loc + next) s = Some t -> Step.run pol 1 s = Some t.
Proof.
  intros L PC D E. unfold decoded in D. rewrite L in D.
  cbn [Step.run]. rewrite (fetch_step _ _ _ _ _ _ _ Im PC D).
  assert (N : length (exit_bytes e) = n).
  { destruct e; cbn [exit_line exit_instrs exit_bytes option_map flat_map] in L |- *;
      try discriminate; injection L as <- <-; now rewrite app_nil_r. }
  unfold exit_offset. rewrite N. replace (code_base loc + (next - Z.of_nat n) + Z.of_nat n)
    with (code_base loc + next) by ring. now rewrite E.
Qed.

Definition returned es c t :=
  rip t = w64 (pc_word loc (Blocks.rip c)) /\ registers loc (Blocks.gpr c) t /\ flags c t /\
  (forall x, byte t x = stack_bytes loc es s x) /\
  (forall z j, lane t z j = lane s z j) /\ (forall k j, kbit t k j = kbit s k j) /\ cf t = cf s.

Definition pushed s a word := with_mem s
  (write_mem (mem s) (address_of loc a) 8 (byte_of word)).

Lemma push_result c a saved resume word :
  registers loc (Blocks.gpr c) s -> flags c s ->
  pointer_at c 4 (-8) = Some a -> slot_ok loc pol s (Push a saved) ->
  w64 word = w64 (pc_word loc saved) ->
  let sp := w64 (reg s RSP - 8) in
  let u := pushed s a word in
  store pol s sp 8 (byte_of word) = Some u /\
  returned [Push a saved]
    (Control (At resume) (Instructions.put (Blocks.gpr c) 4 (Ptr a))
        (Blocks.zf c) (update_slots (return_memory c) (Push a saved)))
    (with_pc (set_reg u RSP sp) (code_base loc + resume)).
Proof.
  intros R F P [Addr Allow] Word. cbn zeta.
  pose proof (pointer_value loc c s RSP (-8) a R P) as SP.
  replace (reg s RSP + -8) with (reg s RSP - 8) in SP by ring. rewrite SP, Addr.
  split; [unfold store; now rewrite Allow|].
  unfold returned. split; [reflexivity|]. split.
  - change (registers loc (Instructions.put (Blocks.gpr c) (gpr_index RSP) (Ptr a))
              (set_reg (pushed s a word) RSP (address_of loc a))).
    apply set_register; [exact R|reflexivity].
  - split; [exact F|]. split; [intro x; apply saved_bytes; exact Word|auto].
Qed.

Lemma pop_stack c a target : registers loc (Blocks.gpr c) s -> pointer_at c 4 0 = Some a ->
  slot_ok loc pol s (Pop a target) ->
  reg s RSP = address_of loc a /\
  load 8 s (reg s RSP) = w64 (pc_word loc target) /\
  registers loc (Instructions.put (Blocks.gpr c) 4 (Ptr (offset a 8)))
    (set_reg s RSP (w64 (reg s RSP + 8))).
Proof.
  intros R P [Addr Load]. pose proof (pointer_value loc c s RSP 0 a R P) as A.
  rewrite Z.add_0_r, w64_small, Addr in A by apply w64_range.
  split; [exact A|]. split; [now rewrite A|].
  apply (set_register _ _ _ RSP); [exact R|].
  cbn [represents]. rewrite w64_idem, A. unfold address_of, offset; cbn [fst snd].
  now rewrite Z.add_assoc.
Qed.

Lemma transfer_sound l c next e last es :
  registers loc (Blocks.gpr c) s -> flags c s ->
  rip s = w64 (code_base loc + exit_offset next e) -> decoded images next e ->
  transfer_recorded l c next e = Some (last,es) -> Forall (slot_ok loc pol s) es ->
  exists t, Step.run pol (length (exit_instrs e)) s = Some t /\ returned es last t.
Proof.
  intros R F PC D T Slots.
  assert (Jump : forall i target,
    exit_line e = Some (length (encode i),i) ->
    exec pol i (code_base loc+next) s = Some (with_pc s (code_base loc+target)) ->
    exists t, Step.run pol 1 s = Some t /\
      returned [] (Control (At target) (Blocks.gpr c) (Blocks.zf c) (return_memory c)) t).
  { intros i target L E. eexists; split; [eapply one_step; eassumption|].
    unfold returned. cbn [Blocks.rip Blocks.gpr Blocks.zf pc_word]. repeat split; try reflexivity; assumption. }
  pose proof (transfer_exit_shape _ _ _ _ _ T) as S.
  destruct S as [|disp|disp| | | |disp|short disp]; cbn [transfer_recorded] in T.
  - injection T as <- <-. exists s; split; [reflexivity|].
    unfold returned. cbn [Blocks.rip pc_word]. split; [|repeat split; try assumption; reflexivity].
    unfold exit_offset in PC. cbn [exit_bytes exit_instrs flat_map length Z.of_nat] in PC.
    now rewrite Z.sub_0_r in PC.
  - destruct (pointer_at c 4 (-8)) as [a|] eqn:A; [|discriminate].
    destruct (return_ok l a); [|discriminate]. injection T as <- <-.
    inversion Slots as [|? ? H _]; subst.
    destruct (push_result c a (At next) (next+disp) (code_base loc+next) R F A H eq_refl)
      as [Store Result]. eexists; split; [|exact Result].
    eapply one_step; [|exact PC|exact D|]; [reflexivity|]. cbn [exec].
    rewrite Store. cbn [option_map]. now rewrite Z.add_assoc.
  - destruct (Blocks.zf c) as [b|] eqn:Z; [|discriminate]. injection T as <- <-.
    apply Jump with (i:=JCC CondNE true disp); [reflexivity|].
    cbn [exec holds]. rewrite (F b Z). destruct b; cbn [option_map negb]; now rewrite ?Z.add_assoc.
  - destruct (pointer_at c 4 0) as [a|] eqn:A; [|discriminate].
    destruct (return_ok l a); [|discriminate]. destruct (return_memory c a) as [target|]; [|discriminate].
    injection T as <- <-. inversion Slots as [|? ? H _]; subst.
    destruct (pop_stack _ _ _ R A H) as [_ [Load Reg]].
    eexists; split; [eapply one_step; [|exact PC|exact D|]; reflexivity|].
    unfold returned. split; [cbn [Blocks.rip]; rewrite rip_with_pc, Load; apply w64_idem|].
    split; [exact Reg|]. split; [exact F|repeat split; reflexivity].
  - destruct (pointer_at c 4 (-8)) as [a|] eqn:A; [|discriminate].
    destruct (Blocks.gpr c 5%nat) as [n| |] eqn:BP; try discriminate.
    destruct (return_ok l a); [|discriminate]. injection T as <- <-.
    inversion Slots as [|? ? H _]; subst.
    assert (W : w64 (reg s RBP) = w64 (pc_word loc (SavedWord (stack_word n)))).
    { specialize (R RBP). change (represents loc (Blocks.gpr c 5%nat) (reg s RBP)) in R.
      rewrite BP in R. change (reg s RBP = w64 n) in R. now rewrite R. }
    destruct (push_result _ _ _ next _ R F A H W) as [Store Result].
    eexists; split; [|exact Result]. eapply one_step; [|exact PC|exact D|]; [reflexivity|].
    cbn [exec]. now rewrite Store.
  - destruct (pointer_at c 4 0) as [a|] eqn:A; [|discriminate].
    destruct (return_ok l a); [|discriminate].
    destruct (return_memory c a) as [[target| |v]|]; try discriminate.
    injection T as <- <-. inversion Slots as [|? ? H _]; subst.
    destruct (pop_stack _ _ _ R A H) as [_ [Load Reg]].
    eexists; split; [eapply one_step; [|exact PC|exact D|]; reflexivity|].
    unfold returned. split; [reflexivity|]. split.
    + apply (set_register _ _ _ RBP); [exact Reg|].
      cbn [represents]. now rewrite Load.
    + split; [exact F|repeat split; reflexivity].
  - destruct (Blocks.zf c) as [b|] eqn:Z; [|discriminate]. injection T as <- <-.
    apply Jump with (i:=JCC CondE true disp); [reflexivity|].
    cbn [exec holds]. rewrite (F b Z). destruct b; cbn [option_map]; now rewrite ?Z.add_assoc.
  - injection T as <- <-. apply Jump with (i:=JMP short disp); [reflexivity|cbn [exec]; now rewrite Z.add_assoc].
Qed.
End Exit.

Definition exits p := flat_map (fun section => match section with
  | Code b => [(after p b, terminator b)] | Padding _ => [] end) (sections p).
Definition actual raw (x : Z * option instr) := match exit_line (snd x) with
  | Some _ => fetch [(0,raw)] (exit_offset (fst x) (snd x)) | None => None end.
Definition certificate p raw := map (actual raw) (exits p) = map (fun x => exit_line (snd x)) (exits p).

Definition contract p raw := forall next e, In (next,e) (exits p) ->
  forall loc pol l c last es s, images_ok (code_base loc) [(0,raw)] s ->
  registers loc (Blocks.gpr c) s -> flags c s ->
  rip s = w64 (code_base loc + exit_offset next e) ->
  transfer_recorded l c next e = Some (last,es) -> Forall (slot_ok loc pol s) es ->
  exists t, Step.run pol (length (exit_instrs e)) s = Some t /\ returned loc s es last t.

Theorem certified p raw : certificate p raw -> contract p raw.
Proof.
  intros C next e B loc pol l c last es s Im Reg Flag PC T Slots.
  apply (transfer_sound loc [(0,raw)] pol s Im l c next e last es Reg Flag PC); try assumption.
  pose proof (member_map_eq _ _ _ C _ B) as D.
  unfold actual in D. cbn [fst snd] in D. unfold decoded. destruct (exit_line e); auto.
Qed.
