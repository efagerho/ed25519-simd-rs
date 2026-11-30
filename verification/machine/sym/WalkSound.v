From Machine.core.theory Require Alignment.
(* Soundness of [Walk.walk] for the core machine.

   From a core state whose linked images are loaded, whose read-only input
   rows and caller frame lie outside a private stack window, a trace whose
   result is [Some mask] gives a checked core run. Fetches stay in the images.
   Data reads use the images, input rows, private stack and caller return slot.
   The run returns [mask] in RAX, restores the stack pointer and all other
   general registers, and confines stores to the private window. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics BitWords RoundTrip Program Policy Memory Reads.
From Machine.core.theory Require Access BlockAccess.
Module Guard := Machine.core.Access.
Module GuardFacts := Machine.core.theory.Access.
From Machine.sym Require Circuit CircuitFacts.
From Machine.sym Require Import Walk Wires.
Import ListNotations.
Local Open Scope Z_scope.

Module MT := Circuit.
Module CF := CircuitFacts.

Definition gn (b : nat) : gpr := match gpr_of_num (Z.of_nat b) with Some g => g | None => RAX end.

Lemma gn_gnum g : gn (gnum g) = g.
Proof. destruct g; reflexivity. Qed.

Section Sound.
Variables (s0 : state) (slide : Z) (images : list image) (rows : nat -> nat) (pad : nat) (depth : Z).

Definition entry := 8 + 16 * Z.of_nat pad.
Definition top := reg s0 RSP.
Definition bottom := entry - depth.
(* The concrete address of the walker's stack offset [x]. *)
Definition at_ (x : Z) := top - entry + x.
Definition writable_window (x : Z) : bool := (top - depth <=? x) && (x <? top).
Definition pol := Policy writable_window.

Definition readable x :=
 BlockAccess.image_byte slide images x ||
 GuardFacts.within (top-depth) (depth+8) x ||
 GuardFacts.within (reg s0 RSI) (64*Z.of_nat(rows (gnum RSI))) x ||
 GuardFacts.within (reg s0 RDI) (64*Z.of_nat(rows (gnum RDI))) x.
Definition permissions := Guard.Permissions (BlockAccess.image_byte slide images) readable.

(* Lane [j] of input row [r] at base register [b], and lane [j] of the
   initial vector register [z]. *)
Definition inp (j b r : nat) : Z :=
  load 8 s0 (w64 (reg s0 (gn b) + 64 * Z.of_nat r) + 8 * Z.of_nat j).
Definition ini (j z : nat) : Z := lane s0 z j.

Definition gates (s : MT.data) := rev (MT.reversed s).
Definition val (s : MT.data) (j : nat) (a : MT.arg) : Z := Wires.value j (gates s) inp ini a.
Definition mval (s : MT.data) (a : MT.arg) : Z := MT.mask_value (gates s) a inp ini.

Definition bitwise (s : MT.data) (a : MT.arg) :=
  CF.earlier (MT.count s) a = true /\ forall j, (j < 8)%nat -> val s j a = 0 \/ val s j a = 1.

Definition slot_ok (s : MT.data) (c : state) (x : Z) (sl : MT.slot) : Prop :=
  match sl with
  | MT.CallerPC => x = entry
  | MT.SavedBP => load 8 c (at_ x) = reg s0 RBP
  | MT.CodePC p => load 8 c (at_ x) = w64 (slide + p)
  | MT.LaneWord v j => CF.earlier (MT.count s) v = true /\ (j < 8)%nat /\ load 8 c (at_ x) = val s j v
  end.

Definition flags_ok (s : MT.data) (c : state) : Prop :=
  match MT.flags s with
  | MT.MaskTest a => bitwise s a /\ zf c = Some (mval s a =? 0)
  | MT.EaxCompare a imm => bitwise s a /\ zf c = Some (mval s a =? imm)
  | _ => True
  end.

Definition bp_ok (f : MT.frame) (c : state) : Prop :=
  match MT.bp f with None => reg c RBP = reg s0 RBP | Some b => reg c RBP = at_ b end.

Record inv (pc : Z) (f : MT.frame) (s : MT.data) (c : state) : Prop := Inv {
  inv_rip : rip c = w64 (slide + pc);
  inv_rsp : reg c RSP = at_ (MT.sp f);
  inv_rbp : bp_ok f c;
  inv_gpr : forall g, g <> RAX -> g <> RSP -> g <> RBP -> reg c g = reg s0 g;
  inv_count : MT.count s = length (MT.reversed s);
  inv_scope : forall z, CF.earlier (MT.count s) (MT.regs s z) = true;
  inv_lanes : forall z j, (j < 8)%nat -> lane c z j = val s j (MT.regs s z);
  inv_masks : forall k a, MT.masks s k = Some a ->
    bitwise s a /\ forall j, kbit c k j = (j <? 8)%nat && (val s j a =? 1);
  inv_eax : forall a, MT.eax s = Some a -> bitwise s a /\ reg c RAX = mval s a;
  inv_flags : flags_ok s c;
  inv_slots : forall x sl, MT.stack f x = Some sl ->
    bottom <= x <= entry /\ x mod 8 = 0 /\ slot_ok s c x sl;
  inv_memory : forall x, writable_window x = false -> byte c x = byte s0 x
}.
Arguments inv_rip {pc f s c} _. Arguments inv_rsp {pc f s c} _. Arguments inv_rbp {pc f s c} _.
Arguments inv_gpr {pc f s c} _ _. Arguments inv_count {pc f s c} _. Arguments inv_scope {pc f s c} _ _.
Arguments inv_lanes {pc f s c} _ _ _. Arguments inv_masks {pc f s c} _ _ _. Arguments inv_eax {pc f s c} _ _.
Arguments inv_flags {pc f s c} _. Arguments inv_slots {pc f s c} _ _ _. Arguments inv_memory {pc f s c} _ _.

Ltac keep Iv := first
  [ exact (inv_rip Iv) | exact (inv_rsp Iv) | exact (inv_rbp Iv) | exact (inv_gpr Iv)
  | exact (inv_count Iv) | exact (inv_scope Iv) | exact (inv_lanes Iv) | exact (inv_masks Iv)
  | exact (inv_eax Iv) | exact (inv_flags Iv) | exact (inv_slots Iv) | exact (inv_memory Iv) ].
Ltac same := intros; reflexivity.

(* The images are loaded and lie in the address space. *)
Local Notation images_ok := (Images.images_ok slide images).

(* The caller's frame: the stack top is [pad] words above a 64-byte
   boundary, [depth] bytes of stack below it are the routine's to write, and
   neither the images nor the input rows lie in those bytes. *)
Hypothesis pad_small : (pad < 4)%nat.
Hypothesis top_mod : top mod 64 = entry.
Hypothesis depth_room : 0 <= depth <= top.
Hypothesis images_in : images_ok s0.
Hypothesis images_out : forall a bs, In (a, bs) images ->
  forall k, (k < length bs)%nat -> writable_window (slide + a + Z.of_nat k) = false.
Hypothesis inputs_out : forall b r j i, (b = RSI \/ b = RDI) -> (r < rows (gnum b))%nat ->
  (j < 8)%nat -> (i < 8)%nat ->
  writable_window (w64 (reg s0 b + 64 * Z.of_nat r) + 8 * Z.of_nat j + Z.of_nat i) = false.

Hypothesis input_room : forall b,b=RSI \/ b=RDI -> reg s0 b+64*Z.of_nat(rows (gnum b))<=2^64.

Lemma top_range : 0 <= top < 2^64.
Proof. apply reg_range. Qed.

Lemma entry_range : 8 <= entry < 64.
Proof. unfold entry. lia. Qed.

Lemma at_range x : bottom <= x <= entry -> top - depth <= at_ x <= top.
Proof. unfold at_, bottom. lia. Qed.

Lemma w64_at x : bottom <= x <= entry -> w64 (at_ x) = at_ x.
Proof. intro X. pose proof (at_range x X). pose proof top_range. apply w64_small. lia. Qed.

Lemma at_mod x m : m = 8 \/ m = 64 -> at_ x mod m = x mod m.
Proof.
  intro M. pose proof entry_range. pose proof top_range.
  assert (D : top = 64 * (top / 64) + entry) by (rewrite <- top_mod; apply Z.div_mod; lia).
  unfold at_. rewrite D.
  replace (64 * (top / 64) + entry - entry + x) with (x + (8 * (top / 64)) * 8) by ring.
  destruct M as [->| ->]; [now rewrite Z.mod_add by lia|].
  replace (x + 8 * (top / 64) * 8) with (x + (top / 64) * 64) by ring. now rewrite Z.mod_add by lia.
Qed.

Lemma window_at x : writable_window (at_ x) = (bottom <=? x) && (x <? entry).
Proof.
  unfold writable_window, at_, bottom.
  destruct (Z.leb_spec (top - depth) (top - entry + x)), (Z.leb_spec (entry - depth) x),
           (Z.ltb_spec (top - entry + x) top), (Z.ltb_spec x entry); cbn; lia.
Qed.

Lemma permitted_at a n : bottom <= a -> a + Z.of_nat n <= entry -> permitted pol (at_ a) n = true.
Proof.
  intros A N. unfold permitted. apply forallb_forall. intros i I. apply in_seq in I.
  cbn [writable pol]. replace (at_ a + Z.of_nat i) with (at_ (a + Z.of_nat i)) by (unfold at_; ring).
  rewrite window_at. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
Qed.

(* The images stay loaded while the bytes outside the window are kept. *)
Lemma images_kept c : (forall x, writable_window x = false -> byte c x = byte s0 x) -> images_ok c.
Proof.
  intros M a bs In. destruct (images_in a bs In) as [L R]. split; [|exact R].
  intros k K. rewrite M by exact (images_out a bs In k K). apply L, K.
Qed.

(* The walker's frame. *)
Lemma walk_check n pc f s m :
  MT.result (walk n rows images bottom entry pc f s) inp ini = Some m ->
  bottom <= MT.sp f <= entry /\ MT.sp f mod 8 = 0.
Proof.
  destruct n; cbn [walk]; [discriminate|].
  destruct ((bottom <=? MT.sp f) && (MT.sp f <=? entry) && (MT.sp f mod 8 =? 0)) eqn:C;
    [|discriminate].
  intros _. apply andb_true_iff in C as [C M]. apply andb_true_iff in C as [B E].
  apply Z.leb_le in B. apply Z.leb_le in E. apply Z.eqb_eq in M. lia.
Qed.

Lemma write_vec_stack f a v x sl : MT.stack (MT.write_vec f a v) x = Some sl ->
  (exists j, (j < 8)%nat /\ x = a + 8 * Z.of_nat j /\ sl = MT.LaneWord v j) \/
  ((forall j, (j < 8)%nat -> x <> a + 8 * Z.of_nat j) /\ MT.stack f x = Some sl).
Proof.
  unfold MT.write_vec. cbn [MT.stack seq fold_left]. unfold MT.write_slot.
  repeat match goal with |- context [x =? ?e] => destruct (Z.eqb_spec x e) end;
  intro H;
  first
    [ right; split; [|exact H]; intros j J;
      assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7)%nat
        as Js by lia;
      repeat destruct Js as [-> | Js]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
    | left; injection H as <-;
      match goal with E : x = a + 8 * Z.of_nat ?j |- _ => exists j; split; [lia|split; [exact E|reflexivity]] end ].
Qed.

Lemma read_vec_lanes f a v : MT.read_vec f a = Some v ->
  forall j, (j < 8)%nat -> MT.stack f (a + 8 * Z.of_nat j) = Some (MT.LaneWord v j).
Proof.
  unfold MT.read_vec. destruct (MT.stack f a) as [[| | | w [|k]]|]; try discriminate.
  destruct (forallb _ (seq 0 8)) eqn:Fa; [|discriminate]. intro H. injection H as <-.
  rewrite forallb_forall in Fa. intros j J. specialize (Fa j ltac:(apply in_seq; lia)).
  destruct (MT.stack f (a + 8 * Z.of_nat j)) as [[| | | w' k']|]; try discriminate.
  apply andb_true_iff in Fa as [E D]. apply Nat.eqb_eq in E.
  destruct (MT.arg_dec w w'); [|discriminate]. now subst.
Qed.

(* Growing the circuit. *)
Lemma gates_emit s d g : gates (MT.emit s d g) = gates s ++ [g].
Proof. reflexivity. Qed.
Lemma gates_emit_mask s k g : gates (MT.emit_mask s k g) = gates s ++ [g].
Proof. reflexivity. Qed.

Lemma value_old s g j a : MT.count s = length (MT.reversed s) -> CF.earlier (MT.count s) a = true ->
  Wires.value j (gates s ++ [g]) inp ini a = val s j a.
Proof.
  intros C E. apply Wires.value_app. unfold gates. now rewrite length_rev, <- C.
Qed.

Lemma value_fresh s g j : MT.count s = length (MT.reversed s) ->
  Wires.value j (gates s ++ [g]) inp ini (MT.Wire (MT.count s)) = MT.denote (val s j) g.
Proof.
  intro C. replace (MT.count s) with (length (gates s)) by (unfold gates; now rewrite length_rev).
  apply Wires.value_new.
Qed.

Lemma bitwise_grow s s' a : MT.count s' = S (MT.count s) ->
  (forall j, val s' j a = val s j a \/ CF.earlier (MT.count s) a = false) ->
  bitwise s a -> bitwise s' a.
Proof.
  intros C V [E B]. split; [rewrite C; apply (Wires.earlier_mono (MT.count s)); [lia|exact E]|].
  intros j J. destruct (V j) as [-> | F]; [exact (B j J)|congruence].
Qed.

(* Mask words. *)

Lemma mval_word s a : mval s a = MT.mask_word 8 (fun j => val s j a).
Proof. reflexivity. Qed.

Lemma mval_range s a : bitwise s a -> 0 <= mval s a < 256.
Proof.
  intros [_ B]. rewrite mval_word. exact (proj1 (CF.mask_word_bits 8 _ B)).
Qed.

Lemma kbits_mval s c k a : bitwise s a ->
  (forall j, kbit c k j = (j <? 8)%nat && (val s j a =? 1)) -> bits_value 16 (kbit c k) = mval s a.
Proof.
  intros [_ B] K. rewrite (bits_value_ext 16 _ (fun j => (j <? 8)%nat && (val s j a =? 1)))
    by (intros; apply K).
  rewrite (zero_extended 8 8) by (intros j J; now replace (j <? 8)%nat with false
                                     by (symmetry; apply Nat.ltb_ge; lia)).
  rewrite mval_word. apply pack_bits_ext;intros j J. unfold b2z;rewrite (proj2(Nat.ltb_lt j 8) J).
  destruct (B j J) as [->| ->];reflexivity.
Qed.

(* A 32-bit compare of a small register value with a sign-extended immediate. *)
Lemma cmp32 x imm : 0 <= x < 256 -> fits_signed 32 imm = true ->
  ((x mod 2^32 - imm mod 2^32) mod 2^32 =? 0) = (x =? imm).
Proof.
  intros X F. unfold fits_signed in F. apply andb_true_iff in F as [F1 F2].
  apply Z.leb_le in F1. apply Z.ltb_lt in F2. cbn in F1, F2.
  rewrite (Z.mod_small x) by lia.
  destruct (Z.eqb_spec x imm) as [->|N].
  - rewrite (Z.mod_small imm) by lia. now rewrite Z.sub_diag, Z.mod_0_l, Z.eqb_refl by lia.
  - apply Z.eqb_neq. intro M. apply Z.mod_divide in M; [|lia]. destruct M as [q Q].
    destruct (Z.ltb_spec imm 0).
    + rewrite <- (Z.mod_unique imm (2^32) (-1) (imm + 2^32)) in Q by lia. nia.
    + rewrite Z.mod_small in Q by lia. nia.
Qed.

(* Gate denotations agree with the machine's lane operations on lanes. *)
Hint Rewrite low64_w64 : lanes.

Lemma land_range x y : 0 <= x < 2^64 -> 0 <= y < 2^64 -> w64 (Z.land x y) = Z.land x y.
Proof.
  intros X Y. unfold w64. rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc.
  rewrite Z.land_ones by lia. now rewrite Z.mod_small by lia.
Qed.

(* The run returns to the caller with [mask] in RAX. *)
Definition returned (c : state) (mask : Z) : Prop :=
  rip c = load 8 s0 top /\ reg c RSP = w64 (top + 8) /\ reg c RAX = mask /\
  (forall g, g <> RAX -> g <> RSP -> reg c g = reg s0 g) /\
  (forall x, writable_window x = false -> byte c x = byte s0 x).

Definition reaches (c : state) (m : Z) : Prop :=
  exists k c', Guard.run permissions pol k c = Some c' /\ returned c' m.

Definition sim (n : nat) : Prop := forall pc f s c m, inv pc f s c ->
  MT.result (walk n rows images bottom entry pc f s) inp ini = Some m -> reaches c m.

Lemma sim_step n pc f s c c' m : sim n -> Guard.step permissions pol c = Some c' -> inv pc f s c' ->
  MT.result (walk n rows images bottom entry pc f s) inp ini = Some m -> reaches c m.
Proof.
  intros IH Ss Iv H. destruct (IH _ _ _ _ _ Iv H) as [k [t [R Ret]]].
  exists (S k), t. cbn [Guard.run]. rewrite Ss. now split.
Qed.

(* Reads of canonical values. *)
Lemma w64_lane c z j : w64 (lane c z j) = lane c z j.
Proof. apply w64_idem. Qed.
Lemma w64_reg c r : w64 (reg c r) = reg c r.
Proof. apply w64_idem. Qed.
Lemma lane_range c z j : 0 <= lane c z j < 2^64.
Proof. apply w64_range. Qed.

(* A data state that appends one gate keeps the values of earlier arguments. *)
Definition extends (s s' : MT.data) : Prop :=
  MT.count s' = S (MT.count s) /\ exists g, gates s' = gates s ++ [g].

Section Extends.
Variables (s s' : MT.data).
Hypothesis C : MT.count s = length (MT.reversed s).
Hypothesis X : extends s s'.

Lemma val_ext j a : CF.earlier (MT.count s) a = true -> val s' j a = val s j a.
Proof. intro E. destruct X as [_ [g G]]. unfold val at 1. rewrite G. now apply value_old. Qed.

Lemma earlier_ext a : CF.earlier (MT.count s) a = true -> CF.earlier (MT.count s') a = true.
Proof. destruct X as [N _]. rewrite N. apply Wires.earlier_mono. lia. Qed.

Lemma bitwise_ext a : bitwise s a -> bitwise s' a.
Proof.
  intros [E B]. split; [now apply earlier_ext|]. intros j J. rewrite val_ext by exact E. now apply B.
Qed.

Lemma mval_ext a : CF.earlier (MT.count s) a = true -> mval s' a = mval s a.
Proof. intro E. rewrite !mval_word. apply pack_bits_ext. intros j _. now apply val_ext. Qed.

Lemma slot_ext c x sl : slot_ok s c x sl -> slot_ok s' c x sl.
Proof.
  destruct sl; cbn [slot_ok]; try exact (fun H => H).
  intros [E [J L]]. split; [now apply earlier_ext|split; [exact J|]]. rewrite val_ext by exact E. exact L.
Qed.

Lemma flags_ext c : MT.flags s' = MT.flags s -> flags_ok s c -> flags_ok s' c.
Proof.
  unfold flags_ok. intro Fl. rewrite Fl. destruct (MT.flags s); try exact (fun H => H);
  intros [B Z]; (split; [now apply bitwise_ext|]); rewrite mval_ext by apply B; exact Z.
Qed.
End Extends.

(* A slot reads the same from two states that agree on its bytes. *)
Lemma slot_mem s c c' x sl :
  (forall i, (i < 8)%nat -> byte c' (at_ x + Z.of_nat i) = byte c (at_ x + Z.of_nat i)) ->
  slot_ok s c x sl -> slot_ok s c' x sl.
Proof.
  intro B. assert (L : load 8 c' (at_ x) = load 8 c (at_ x)) by (apply load_ext; exact B).
  destruct sl; cbn [slot_ok]; rewrite ?L; exact (fun H => H).
Qed.

Lemma flags_zf s c c' : zf c' = zf c -> flags_ok s c -> flags_ok s c'.
Proof. unfold flags_ok. intro Z. rewrite Z. exact (fun H => H). Qed.

Lemma with_flags_same pc f s c : inv pc f (with_flags s (MT.flags s)) c -> inv pc f s c.
Proof. intro Iv. destruct Iv. constructor; assumption. Qed.

(* Updates of one part of the state. *)
Lemma inv_jump pc pc' f s c next : inv pc f s c -> next = slide + pc' -> inv pc' f s (with_pc c next).
Proof.
  intros Iv ->. constructor; try keep Iv. reflexivity.
Qed.

Lemma inv_assign pc pc' next f s c d a v :
  inv pc f s c -> next = slide + pc' -> CF.earlier (MT.count s) a = true ->
  (forall j, (j < 8)%nat -> w64 (v j) = val s j a) ->
  inv pc' f (MT.assign s d a) (with_pc (set_vec c d v) next).
Proof.
  intros Iv -> E Vs. constructor.
  - reflexivity.
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - intro z. cbn [MT.assign MT.regs MT.count]. unfold State.put.
    destruct (Nat.eqb d z); [exact E|exact (inv_scope Iv z)].
  - intros z j J. rewrite lane_with_pc, lane_set_vec. cbn [MT.assign MT.regs]. unfold State.put.
    rewrite Nat.eqb_sym. destruct (Nat.eqb d z); [exact (Vs j J)|exact (inv_lanes Iv z j J)].
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - keep Iv.
Qed.

Lemma inv_emit pc pc' next f s c d g v :
  inv pc f s c -> next = slide + pc' ->
  (forall j, (j < 8)%nat -> w64 (v j) = MT.denote (val s j) g) ->
  inv pc' f (MT.emit s d g) (with_pc (set_vec c d v) next).
Proof.
  intros Iv -> Vs. pose proof (inv_count Iv) as C.
  assert (X : extends s (MT.emit s d g)) by (split; [reflexivity|exists g; reflexivity]).
  constructor.
  - reflexivity.
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - cbn [MT.emit MT.count MT.reversed length]. now f_equal.
  - intro z. cbn [MT.emit MT.regs]. unfold State.put. destruct (Nat.eqb d z).
    + cbn [CF.earlier MT.count MT.emit]. apply Nat.ltb_lt. lia.
    + exact (earlier_ext s _ C X _ (inv_scope Iv z)).
  - intros z j J. rewrite lane_with_pc, lane_set_vec. cbn [MT.emit MT.regs]. unfold State.put.
    rewrite Nat.eqb_sym. destruct (Nat.eqb d z).
    + rewrite (Vs j J). unfold val at 2. rewrite gates_emit. symmetry. exact (value_fresh s g j C).
    + rewrite (val_ext s _ C X) by exact (inv_scope Iv z). exact (inv_lanes Iv z j J).
  - intros k a M. destruct (inv_masks Iv k a M) as [B K]. split; [exact (bitwise_ext s _ C X a B)|].
    intro j. rewrite (val_ext s _ C X) by apply B. exact (K j).
  - intros a A. destruct (inv_eax Iv a A) as [B R]. split; [exact (bitwise_ext s _ C X a B)|].
    rewrite (mval_ext s _ C X) by apply B. exact R.
  - apply (flags_ext s _ C X); [reflexivity|keep Iv].
  - intros x sl Sx. destruct (inv_slots Iv x sl Sx) as [B [M O]].
    split; [exact B|split; [exact M|exact (slot_ext s _ C X _ _ _ O)]].
  - keep Iv.
Qed.

Lemma inv_emit_mask pc pc' next f s c k g b :
  inv pc f s c -> next = slide + pc' ->
  (forall j, (j < 8)%nat -> MT.denote (val s j) g = 0 \/ MT.denote (val s j) g = 1) ->
  (forall j, (j <? 64)%nat && b j = (j <? 8)%nat && (MT.denote (val s j) g =? 1)) ->
  inv pc' f (MT.emit_mask s k g) (with_pc (set_mask c k b) next).
Proof.
  intros Iv -> Bs Ks. pose proof (inv_count Iv) as C.
  assert (X : extends s (MT.emit_mask s k g)) by (split; [reflexivity|exists g; reflexivity]).
  assert (Fresh : forall j, val (MT.emit_mask s k g) j (MT.Wire (MT.count s)) = MT.denote (val s j) g).
  { intro j. unfold val. rewrite gates_emit_mask. exact (value_fresh s g j C). }
  constructor.
  - reflexivity.
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - cbn [MT.emit_mask MT.count MT.reversed length]. now f_equal.
  - intro z. exact (earlier_ext s _ C X _ (inv_scope Iv z)).
  - intros z j J. cbn [MT.emit_mask MT.regs].
    rewrite (val_ext s _ C X) by exact (inv_scope Iv z). exact (inv_lanes Iv z j J).
  - intros k' a M. cbn [MT.emit_mask MT.masks] in M. unfold State.put in M.
    destruct (Nat.eqb_spec k k') as [<-|N].
    + injection M as <-. split.
      * split; [cbn [CF.earlier MT.emit_mask MT.count]; apply Nat.ltb_lt; lia|].
        intros j J. rewrite Fresh. exact (Bs j J).
      * intro j. rewrite kbit_with_pc, kbit_set_mask_same, Fresh. exact (Ks j).
    + destruct (inv_masks Iv k' a M) as [B K]. split; [exact (bitwise_ext s _ C X a B)|].
      intro j. rewrite kbit_with_pc, kbit_set_mask_other by (intro E; apply N; exact (eq_sym E)).
      rewrite (val_ext s _ C X) by apply B. exact (K j).
  - intros a A. destruct (inv_eax Iv a A) as [B R]. split; [exact (bitwise_ext s _ C X a B)|].
    rewrite (mval_ext s _ C X) by apply B. exact R.
  - apply (flags_ext s _ C X); [reflexivity|keep Iv].
  - intros x sl Sx. destruct (inv_slots Iv x sl Sx) as [B [M O]].
    split; [exact B|split; [exact M|exact (slot_ext s _ C X _ _ _ O)]].
  - keep Iv.
Qed.

(* RAX and the flags change; the circuit does not. *)
Lemma inv_scalar pc pc' f s c c' e fl :
  inv pc f s c -> rip c' = w64 (slide + pc') ->
  (forall g, g <> RAX -> reg c' g = reg c g) ->
  (forall z j, lane c' z j = lane c z j) -> (forall k j, kbit c' k j = kbit c k j) ->
  (forall x, byte c' x = byte c x) ->
  (forall a, e = Some a -> bitwise s a /\ reg c' RAX = mval s a) ->
  flags_ok (MT.Data (MT.regs s) (MT.masks s) e fl (MT.count s) (MT.reversed s)) c' ->
  inv pc' f (MT.Data (MT.regs s) (MT.masks s) e fl (MT.count s) (MT.reversed s)) c'.
Proof.
  intros Iv Rip Rg Ln Kb By Ea Fl. constructor.
  - exact Rip.
  - rewrite Rg by discriminate. keep Iv.
  - pose proof (inv_rbp Iv) as Bp. unfold bp_ok in *. destruct (MT.bp f); rewrite Rg by discriminate; exact Bp.
  - intros g A B D. rewrite Rg by exact A. exact (inv_gpr Iv g A B D).
  - keep Iv.
  - keep Iv.
  - intros z j J. rewrite Ln. exact (inv_lanes Iv z j J).
  - intros k a M. destruct (inv_masks Iv k a M) as [B K]. split; [exact B|]. intro j. rewrite Kb. exact (K j).
  - exact Ea.
  - exact Fl.
  - intros x sl Sx. destruct (inv_slots Iv x sl Sx) as [B [M O]]. split; [exact B|split; [exact M|]].
    apply (slot_mem s c); [intros; apply By|exact O].
  - intros x W. rewrite By. exact (inv_memory Iv x W).
Qed.

(* The frame changes; the vector and mask registers and the circuit do not. *)
Lemma inv_frame pc pc' f f' s fl c c' :
  inv pc f s c -> flags_ok (with_flags s fl) c' -> rip c' = w64 (slide + pc') ->
  reg c' RSP = at_ (MT.sp f') -> bp_ok f' c' ->
  (forall g, g <> RSP -> g <> RBP -> reg c' g = reg c g) ->
  (forall z j, lane c' z j = lane c z j) -> (forall k j, kbit c' k j = kbit c k j) ->
  (forall x sl, MT.stack f' x = Some sl -> bottom <= x <= entry /\ x mod 8 = 0 /\ slot_ok s c' x sl) ->
  (forall x, writable_window x = false -> byte c' x = byte c x) ->
  inv pc' f' (with_flags s fl) c'.
Proof.
  intros Iv Fl Rip Rsp Bp Rg Ln Kb Sl By. constructor.
  - exact Rip.
  - exact Rsp.
  - exact Bp.
  - intros g A B D. rewrite Rg by assumption. exact (inv_gpr Iv g A B D).
  - keep Iv.
  - keep Iv.
  - intros z j J. rewrite Ln. exact (inv_lanes Iv z j J).
  - intros k a M. destruct (inv_masks Iv k a M) as [B K]. split; [exact B|]. intro j. rewrite Kb. exact (K j).
  - intros a A. destruct (inv_eax Iv a A) as [B R]. split; [exact B|]. rewrite Rg by discriminate. exact R.
  - exact Fl.
  - exact Sl.
  - intros x W. rewrite By by exact W. exact (inv_memory Iv x W).
Qed.

(* Stores into the window. *)
Lemma store_window c a n p : bottom <= a -> a + Z.of_nat n <= entry ->
  store pol c (at_ a) n p = Some (with_mem c (write_mem (mem c) (at_ a) (Z.of_nat n) p)).
Proof. intros A N. unfold store. now rewrite permitted_at. Qed.

Lemma slot_store s c t a n p x sl : store pol c (at_ a) n p = Some t ->
  (x + 8 <= a \/ a + Z.of_nat n <= x) -> slot_ok s c x sl -> slot_ok s t x sl.
Proof.
  intros Sto D. apply slot_mem. intros i I. apply (byte_store_out _ _ _ _ _ _ _ Sto). unfold at_. lia.
Qed.

Lemma store_kept c t a n p : store pol c a n p = Some t ->
  forall x, writable_window x = false -> byte t x = byte c x.
Proof. intros Sto x W. unfold byte. now rewrite (store_outside _ _ _ _ _ _ x Sto W). Qed.

Lemma apart8 a x : a mod 8 = 0 -> x mod 8 = 0 ->
  (forall j, (j < 8)%nat -> x <> a + 8 * Z.of_nat j) -> x + 8 <= a \/ a + 64 <= x.
Proof.
  intros A X N.
  assert (Ea : a = 8 * (a / 8)) by (pose proof (Z.div_mod a 8); lia).
  assert (Ex : x = 8 * (x / 8)) by (pose proof (Z.div_mod x 8); lia).
  destruct (Z.le_gt_cases (x + 8) a) as [L|L]; [now left|].
  destruct (Z.le_gt_cases (a + 64) x) as [G|G]; [now right|].
  exfalso. apply (N (Z.to_nat (x / 8 - a / 8))); [lia|]. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma apart_one a x : a mod 8 = 0 -> x mod 8 = 0 -> x <> a -> x + 8 <= a \/ a + 8 <= x.
Proof.
  intros A X N.
  assert (Ea : a = 8 * (a / 8)) by (pose proof (Z.div_mod a 8); lia).
  assert (Ex : x = 8 * (x / 8)) by (pose proof (Z.div_mod x 8); lia).
  lia.
Qed.

(* Operands. *)
Lemma vload_sound pc f s c b dd y next : inv pc f s c -> vload rows f s b dd = Some y ->
  CF.earlier (MT.count s) y = true /\
  forall j, (j < 8)%nat -> Step.vload c (ea c 64 next (Mem b None dd)) j = val s j y.
Proof.
  intros Iv L. unfold vload, MT.load in L. cbn [ea]. rewrite Z.add_0_r.
  remember (disp_value 64 dd) as dv eqn:Edv. clear Edv.
  assert (Row : forall b', (b' = RSI \/ b' = RDI) ->
    (if (0 <=? dv) && (dv <? 64 * Z.of_nat (rows (gnum b'))) && (dv mod 64 =? 0)
     then Some (MT.Input (gnum b') (Z.to_nat (dv / 64))) else None) = Some y ->
    CF.earlier (MT.count s) y = true /\
    forall j, (j < 8)%nat -> Step.vload c (w64 (reg c b' + dv)) j = val s j y).
  { intros b' Bb R.
    destruct ((0 <=? dv) && (dv <? 64 * Z.of_nat (rows (gnum b'))) && (dv mod 64 =? 0)) eqn:Cn;
      [|discriminate R].
    injection R as <-. split; [reflexivity|]. intros j J.
    apply andb_true_iff in Cn as [Cn M]. apply andb_true_iff in Cn as [P Q].
    apply Z.leb_le in P. apply Z.ltb_lt in Q. apply Z.eqb_eq in M.
    assert (D : dv = 64 * Z.of_nat (Z.to_nat (dv / 64)))
      by (rewrite Z2Nat.id by (apply Z.div_pos; lia); pose proof (Z.div_mod dv 64); lia).
    assert (Rr : (Z.to_nat (dv / 64) < rows (gnum b'))%nat).
    { apply Nat2Z.inj_lt. rewrite Z2Nat.id by (apply Z.div_pos; lia). apply Z.div_lt_upper_bound; lia. }
    set (r := Z.to_nat (dv / 64)) in *. clearbody r. subst dv.
    unfold Step.vload. rewrite (inv_gpr Iv b') by (destruct Bb; subst; discriminate).
    change (val s j (MT.Input (gnum b') r)) with (inp j (gnum b') r).
    unfold inp. rewrite gn_gnum.
    apply load_ext. intros i I. apply (inv_memory Iv). apply inputs_out; assumption. }
  destruct b; cbv [gnum gpr_num Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in L; try discriminate L.
  - (* RSP *)
    pose proof (read_vec_lanes _ _ _ L) as Ls.
    destruct (inv_slots Iv _ _ (Ls 0%nat ltac:(lia))) as [B0 [_ [E0 _]]].
    rewrite Z.add_0_r in B0. split; [exact E0|]. intros j J.
    destruct (inv_slots Iv _ _ (Ls j J)) as [Bj [_ [_ [_ Lj]]]].
    unfold Step.vload. rewrite (inv_rsp Iv).
    replace (at_ (MT.sp f) + dv) with (at_ (MT.sp f + dv)) by (unfold at_; ring).
    rewrite w64_at by exact B0.
    replace (at_ (MT.sp f + dv) + 8 * Z.of_nat j) with (at_ (MT.sp f + dv + 8 * Z.of_nat j))
      by (unfold at_; ring).
    exact Lj.
  - exact (Row RSI (or_introl eq_refl) L).
  - exact (Row RDI (or_intror eq_refl) L).
Qed.

Lemma stack_span a n : top-depth<=a -> a+Z.of_nat n<=top+8 ->
 Guard.span_ok readable a n=true.
Proof.
 intros L U. pose proof top_range;pose proof (Z.div_mod top 64 ltac:(lia)) as Parts;rewrite top_mod in Parts.
 assert (64*(2^64/64)=2^64) by reflexivity.
 assert (E:8<=entry<=56) by (unfold entry;lia).
 assert (Limit:top/64<2^64/64) by lia.
 eapply (GuardFacts.span_weaken (GuardFacts.within (top-depth) (depth+8))).
 - intros x X;unfold readable;rewrite X;now rewrite ?orb_true_r,?orb_true_l.
 - apply GuardFacts.span_within;lia.
Qed.

Lemma row_span b d : (b=RSI \/ b=RDI) -> 0<=d -> d+64<=64*Z.of_nat(rows (gnum b)) ->
 Guard.span_ok readable (w64(reg s0 b+d)) 64=true.
Proof.
 intros B L H;pose proof (input_room b B) as End;pose proof (reg_range s0 b) as Start.
 rewrite w64_small by lia.
 eapply (GuardFacts.span_weaken (GuardFacts.within (reg s0 b) (64*Z.of_nat(rows (gnum b))))).
 - intros x X;unfold readable;destruct B as [->| ->];rewrite X;now rewrite ?orb_true_r,?orb_true_l.
 - apply GuardFacts.span_within;change (Z.of_nat 64) with 64;lia.
Qed.

Lemma vload_span pc f s c b dd y next : inv pc f s c -> vload rows f s b dd=Some y ->
 Guard.span_ok readable (ea c 64 next (Mem b None dd)) 64=true.
Proof.
 intros Iv Load;unfold vload,MT.load in Load;cbn [ea];rewrite Z.add_0_r;set(d:=disp_value 64 dd) in *.
 assert (Row:forall base,(base=RSI \/ base=RDI) ->
   (if (0<=?d)&&(d<?64*Z.of_nat(rows (gnum base)))&&(d mod 64=?0)
    then Some(MT.Input (gnum base) (Z.to_nat(d/64))) else None)=Some y ->
   Guard.span_ok readable (w64(reg c base+d)) 64=true).
 { intros base B Input;destruct ((0<=?d)&&(d<?64*Z.of_nat(rows (gnum base)))&&(d mod 64=?0)) eqn:K;[|discriminate Input].
   apply andb_true_iff in K as [Bounds Mod];apply andb_true_iff in Bounds as [L H].
   apply Z.leb_le in L;apply Z.ltb_lt in H;apply Z.eqb_eq in Mod.
   rewrite (inv_gpr Iv base) by (destruct B;subst;discriminate).
   apply row_span;try assumption;pose proof (Z.div_mod d 64 ltac:(lia));lia. }
 destruct b;cbv [gnum gpr_num Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in Load;try discriminate.
 - pose proof (read_vec_lanes _ _ _ Load) as Ls.
   destruct (inv_slots Iv _ _ (Ls 0%nat ltac:(lia))) as [First _].
   destruct (inv_slots Iv _ _ (Ls 7%nat ltac:(lia))) as [Last _].
   change (bottom<=MT.sp f+d+0<=entry) in First;change (bottom<=MT.sp f+d+56<=entry) in Last.
   rewrite (inv_rsp Iv);replace (at_ (MT.sp f)+d) with (at_ (MT.sp f+d)) by (unfold at_;ring).
   rewrite w64_at by lia;apply stack_span;unfold bottom,at_ in *;change (Z.of_nat 64) with 64;lia.
 - apply (Row RSI (or_introl eq_refl) Load).
 - apply (Row RDI (or_intror eq_refl) Load).
Qed.

Lemma literal_read pc len c dd z : literal images (pc+Z.of_nat len+dd)=Some z ->
 Guard.span_ok readable (ea c 8 (slide+pc+Z.of_nat len) (RipRel dd)) 8=true.
Proof.
 intro L;cbn [ea];replace (slide+pc+Z.of_nat len+dd) with (slide+(pc+Z.of_nat len+dd)) by ring.
 eapply (GuardFacts.span_weaken (BlockAccess.image_byte slide images)).
 - intros x X;unfold readable;rewrite X;reflexivity.
 - exact (BlockAccess.literal_span _ _ _ _ _ images_in L).
Qed.

Lemma rip_literal pc f s c len dd z : inv pc f s c -> literal images (pc + Z.of_nat len + dd) = Some z ->
  load 8 c (ea c 8 (slide + pc + Z.of_nat len) (RipRel dd)) = z.
Proof.
  intros Iv L. cbn [ea]. replace (slide + pc + Z.of_nat len + dd) with (slide + (pc + Z.of_nat len + dd)) by ring.
  exact (literal_load slide images c _ z (images_kept c (inv_memory Iv)) L).
Qed.

Lemma binary_lane pc f s c op d a y g r j : inv pc f s c -> (j < 8)%nat ->
  binary op s d a y = Some g -> val s j y = r j -> 0 <= r j < 2^64 ->
  w64 (masked c 0 false d (vbin_lane op (lane c d) (lane c a) r) j) = MT.denote (val s j) g.
Proof.
  intros Iv J B Y R. unfold masked, enabled. cbn [Nat.eqb orb].
  pose proof (inv_lanes Iv d j J) as Ld. pose proof (inv_lanes Iv a j J) as La.
  pose proof (lane_range c d j) as Rd. pose proof (lane_range c a j) as Ra.
  destruct op; cbn [binary] in B; try discriminate B; injection B as <-; cbn [vbin_lane MT.denote];
    rewrite Y, <- La; try rewrite <- Ld.
  - unfold Bits.vpaddq. now rewrite low64_w64, w64_idem.
  - unfold Bits.vpsubq. now rewrite low64_w64, w64_idem.
  - unfold Bits.vpmullq. now rewrite low64_w64, w64_idem.
  - now apply land_range.
  - rewrite !low64_w64, (w64_small (lane c a j)), (w64_small (r j)) by lia.
    apply w64_small. lia.
  - unfold madd52. now rewrite low64_w64, w64_idem.
  - unfold madd52. now rewrite low64_w64, w64_idem.
Qed.

Lemma cmp_zf pc f s c a imm : inv pc f s c -> MT.cmp s = Some (a, imm) ->
  zf c = Some (mval s a =? imm).
Proof.
  intros Iv Cm. pose proof (inv_flags Iv) as Fl. unfold flags_ok, MT.cmp in *.
  destruct (MT.flags s); try discriminate Cm; injection Cm as <- <-; exact (proj2 Fl).
Qed.

Lemma valid_shift lft d a cnt : valid (VSHIFT lft d a cnt) = true -> 0 <= cnt.
Proof.
  cbn [valid]. intro V. apply andb_true_iff in V as [_ F]. unfold fits_unsigned in F.
  apply andb_true_iff in F as [F _]. now apply Z.leb_le in F.
Qed.

Lemma valid_cmp imm : valid (ALUri Cmp W32 RAX imm ImmAcc) = true -> fits_signed 32 imm = true.
Proof. cbn [valid valid_imm]. intro V. apply andb_true_iff in V as [V _]. exact V. Qed.



(* One lemma per form the walker accepts. Each names the instruction, the
   walker's side conditions and its continuation; the machine takes one
   step and the invariant holds again. *)
Section Cases.
Variables (n : nat) (pc : Z) (len : nat) (f : MT.frame) (s : MT.data) (c : state) (m : Z).
Hypothesis IH : sim n.
Hypothesis Iv : inv pc f s c.
Let next := slide + pc + Z.of_nat len.
Let pc' := pc + Z.of_nat len.
Let go f' s' := MT.result (walk n rows images bottom entry pc' f' s') inp ini = Some m.
Let Next : next = slide + pc'.
Proof. unfold next, pc'. ring. Qed.

Lemma case_vmov_reg d z :
  Guard.step permissions pol c = exec pol (VMOV true d O false (VReg z)) next c ->
  go f (MT.assign s d (MT.regs s z)) -> reaches c m.
Proof.
  intros St H. eapply (sim_step n _ _ _ c (with_pc (set_vec c d (lane c z)) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_assign pc); [exact Iv|exact Next|exact (inv_scope Iv z)|].
  intros j J. rewrite w64_lane. exact (inv_lanes Iv z j J).
Qed.

Lemma case_xor_self d a z :
  Guard.step permissions pol c = exec pol (VBIN VPXORQ d O false a (VReg z)) next c -> Nat.eqb a z = true ->
  go f (MT.assign s d (MT.Lit 0)) -> reaches c m.
Proof.
  intros St E H. apply Nat.eqb_eq in E. subst z.
  eapply (sim_step n _ _ _ c (with_pc (set_vec c d (masked c 0 false d
           (vbin_lane VPXORQ (lane c d) (lane c a) (lane c a)))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_assign pc); [exact Iv|exact Next|reflexivity|].
  intros j J. cbn [masked enabled Nat.eqb orb vbin_lane]. now rewrite Z.lxor_nilpotent.
Qed.

Lemma case_vbin_reg op d a z g :
  Guard.step permissions pol c = exec pol (VBIN op d O false a (VReg z)) next c ->
  binary op s d a (MT.regs s z) = Some g -> go f (MT.emit s d g) -> reaches c m.
Proof.
  intros St B H.
  eapply (sim_step n _ _ _ c (with_pc (set_vec c d (masked c 0 false d
           (vbin_lane op (lane c d) (lane c a) (lane c z)))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_emit pc); [exact Iv|exact Next|]. intros j J.
  apply (binary_lane pc f s c op d a (MT.regs s z) g (lane c z) j Iv J B);
    [symmetry; exact (inv_lanes Iv z j J)|apply lane_range].
Qed.

Lemma case_vbin_mem op d a b dd y g :
  Guard.step permissions pol c = exec pol (VBIN op d O false a (VMem (Mem b None dd))) next c ->
  vload rows f s b dd = Some y -> go f (MT.emit s d g) -> binary op s d a y = Some g -> reaches c m.
Proof.
  intros St L H B.
  eapply (sim_step n _ _ _ c (with_pc (set_vec c d (masked c 0 false d
           (vbin_lane op (lane c d) (lane c a) (Step.vload c (ea c 64 next (Mem b None dd)))))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  destruct (vload_sound pc f s c b dd y next Iv L) as [_ Vs].
  apply (inv_emit pc); [exact Iv|exact Next|]. intros j J.
  apply (binary_lane pc f s c op d a y g _ j Iv J B); [symmetry; exact (Vs j J)|apply load8_range].
Qed.

Lemma case_vbin_rip op d a dd z g :
  Guard.step permissions pol c = exec pol (VBIN op d O false a (VBcst (RipRel dd))) next c ->
  literal images (pc + Z.of_nat len + dd) = Some z -> go f (MT.emit s d g) ->
  binary op s d a (MT.Lit z) = Some g -> reaches c m.
Proof.
  intros St L H B.
  eapply (sim_step n _ _ _ c (with_pc (set_vec c d (masked c 0 false d
           (vbin_lane op (lane c d) (lane c a) (fun _ => load 8 c (ea c 8 next (RipRel dd)))))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_emit pc); [exact Iv|exact Next|]. intros j J.
  apply (binary_lane pc f s c op d a (MT.Lit z) g _ j Iv J B);
    [symmetry; exact (rip_literal pc f s c len dd z Iv L)|apply load8_range].
Qed.

Lemma case_shift_left d a cnt :
  Guard.step permissions pol c = exec pol (VSHIFT true d a cnt) next c -> valid (VSHIFT true d a cnt) = true ->
  go f (MT.emit s d (MT.LeftQ (MT.regs s a) (Z.to_nat cnt))) -> reaches c m.
Proof.
  intros St V H. pose proof (valid_shift _ _ _ _ V) as P.
  eapply (sim_step n _ _ _ c (with_pc (set_vec c d (fun j => w64 (Z.shiftl (lane c a j) cnt))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_emit pc); [exact Iv|exact Next|]. intros j J. cbn [MT.denote].
  rewrite <- (inv_lanes Iv a j J). unfold Bits.vpsllq. rewrite low64_w64, w64_idem, Z2Nat.id by exact P.
  reflexivity.
Qed.

Lemma case_shift_right d a cnt :
  Guard.step permissions pol c = exec pol (VSHIFT false d a cnt) next c -> valid (VSHIFT false d a cnt) = true ->
  go f (MT.emit s d (MT.ShiftQ (MT.regs s a) (Z.to_nat cnt))) -> reaches c m.
Proof.
  intros St V H. pose proof (valid_shift _ _ _ _ V) as P.
  eapply (sim_step n _ _ _ c (with_pc (set_vec c d (fun j => Z.shiftr (lane c a j) cnt)) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_emit pc); [exact Iv|exact Next|]. intros j J. cbn [MT.denote].
  rewrite <- (inv_lanes Iv a j J). unfold Bits.vpsrlq. rewrite Z2Nat.id by exact P.
  pose proof (lane_range c a j) as R. apply w64_small. rewrite Z.shiftr_div_pow2 by exact P.
  assert (1 <= 2 ^ cnt) by (pose proof (Z.pow_pos_nonneg 2 cnt ltac:(lia) P); lia).
  split; [apply Z.div_pos; lia|]. apply (Z.le_lt_trans _ (lane c a j)); [|lia].
  apply Z.div_le_upper_bound; nia.
Qed.

Lemma case_vmov_mem d b dd s' :
  Guard.step permissions pol c = exec pol (VMOV false d O false (VMem (Mem b None dd))) next c ->
  option_map (MT.assign s d) (vload rows f s b dd) = Some s' -> go f s' -> reaches c m.
Proof.
  intros St L H. destruct (vload rows f s b dd) as [y|] eqn:Ly; [|discriminate L].
  injection L as <-. destruct (vload_sound pc f s c b dd y next Iv Ly) as [E Vs].
  eapply (sim_step n _ _ _ c (with_pc (set_vec c d (masked c 0 false d
           (Step.vload c (ea c 64 next (Mem b None dd))))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_assign pc); [exact Iv|exact Next|exact E|]. intros j J.
  cbn [masked enabled Nat.eqb orb]. rewrite <- (Vs j J). unfold Step.vload.
  apply w64_small, load8_range.
Qed.

Lemma case_broadcast d dd s' :
  Guard.step permissions pol c = exec pol (VPBROADCASTQm d (RipRel dd)) next c ->
  option_map (fun z => MT.assign s d (MT.Lit z)) (literal images (pc + Z.of_nat len + dd)) = Some s' ->
  go f s' -> reaches c m.
Proof.
  intros St L H. destruct (literal images (pc + Z.of_nat len + dd)) as [z|] eqn:Lz; [|discriminate L].
  injection L as <-.
  eapply (sim_step n _ _ _ c (with_pc (set_vec c d (fun _ => load 8 c (ea c 8 next (RipRel dd)))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  assert (Lv : load 8 c (ea c 8 next (RipRel dd)) = z) by exact (rip_literal pc f s c len dd z Iv Lz).
  apply (inv_assign pc); [exact Iv|exact Next|reflexivity|]. intros j J. cbv beta.
  rewrite Lv. apply w64_small. rewrite <- Lv. apply load8_range.
Qed.

Lemma case_cmpeq k a z :
  Guard.step permissions pol c = exec pol (VPCMPEQQ k O a (VReg z)) next c ->
  go f (MT.emit_mask s k (MT.EqQ (MT.regs s a) (MT.regs s z))) -> reaches c m.
Proof.
  intros St H.
  eapply (sim_step n _ _ _ c (with_pc (set_mask c k (fun j =>
           (j <? 8)%nat && enabled c 0 j && (lane c a j =? lane c z j))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_emit_mask pc); [exact Iv|exact Next| |].
  - intros j J. cbn [MT.denote]. destruct (_ =? _); auto.
  - intro j. cbn [MT.denote enabled Nat.eqb orb]. destruct (Nat.ltb_spec j 8) as [J|J].
    + replace (j <? 64)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
      rewrite (inv_lanes Iv a j J), (inv_lanes Iv z j J). now destruct (_ =? _).
    + now rewrite andb_false_r.
Qed.

Lemma case_cmplt k a dd z :
  Guard.step permissions pol c = exec pol (VPCMPUQ k O a (VBcst (RipRel dd)) 1) next c ->
  literal images (pc + Z.of_nat len + dd) = Some z ->
  go f (MT.emit_mask s k (MT.LessUQ (MT.regs s a) (MT.Lit z))) -> reaches c m.
Proof.
  intros St L H.
  eapply (sim_step n _ _ _ c (with_pc (set_mask c k (fun j =>
           (j <? 8)%nat && enabled c 0 j &&
           cmp_holds 1 (lane c a j) (load 8 c (ea c 8 next (RipRel dd))))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  assert (Lz : load 8 c (ea c 8 next (RipRel dd)) = z) by exact (rip_literal pc f s c len dd z Iv L).
  assert (Rz : 0 <= z < 2^64) by (rewrite <- Lz; apply load8_range).
  apply (inv_emit_mask pc); [exact Iv|exact Next| |].
  - intros j J. cbn [MT.denote]. destruct (_ <? _); auto.
  - intro j. cbn [MT.denote enabled Nat.eqb orb cmp_holds]. rewrite Lz. destruct (Nat.ltb_spec j 8) as [J|J].
    + replace (j <? 64)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
      change (val s j (MT.Lit z)) with z.
      rewrite <- (inv_lanes Iv a j J), !low64_w64, w64_lane, (w64_small z) by exact Rz.
      now destruct (_ <? _).
    + now rewrite andb_false_r.
Qed.

Lemma case_kor k a b x y :
  Guard.step permissions pol c = exec pol (KBIN KOR k a b) next c ->
  MT.masks s a = Some x -> MT.masks s b = Some y -> go f (MT.emit_mask s k (MT.OrK x y)) -> reaches c m.
Proof.
  intros St Mx My H.
  eapply (sim_step n _ _ _ c (with_pc (set_mask c k (fun j =>
           (j <? 16)%nat && (kbit c a j || kbit c b j))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  destruct (inv_masks Iv a x Mx) as [[_ Bx] Kx]. destruct (inv_masks Iv b y My) as [[_ By] Ky].
  apply (inv_emit_mask pc); [exact Iv|exact Next| |].
  - intros j J. cbn [MT.denote]. destruct (Bx j J) as [-> | ->], (By j J) as [-> | ->]; cbn; auto.
  - intro j. cbn [MT.denote]. rewrite Kx, Ky. destruct (Nat.ltb_spec j 8) as [J|J].
    + replace (j <? 64)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
      replace (j <? 16)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
      destruct (Bx j J) as [-> | ->], (By j J) as [-> | ->]; reflexivity.
    + cbn [andb orb]. now rewrite !andb_false_r.
Qed.

Lemma case_kortest k k' x :
  Guard.step permissions pol c = exec pol (KORTESTW k k') next c -> Nat.eqb k k' = true ->
  MT.masks s k = Some x -> go f (with_flags s (MT.MaskTest x)) -> reaches c m.
Proof.
  intros St E Mx H. apply Nat.eqb_eq in E. subst k'.
  set (v := bits_value 16 (fun j => kbit c k j || kbit c k j)).
  eapply (sim_step n _ _ _ c (with_pc (set_flags c (Some (v =? 0)) (Some (v =? 65535))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  destruct (inv_masks Iv k x Mx) as [B K].
  apply (inv_scalar pc _ f s c).
  - exact Iv.
  - rewrite Next. reflexivity.
  - same.
  - same.
  - same.
  - same.
  - intros a A. exact (inv_eax Iv a A).
  - split; [exact B|]. cbn [zf with_pc set_flags]. f_equal. f_equal. unfold v.
    rewrite (bits_value_ext 16 _ (kbit c k)) by (intros; apply orb_diag).
    exact (kbits_mval s c k x B K).
Qed.

Lemma case_kmov k x :
  Guard.step permissions pol c = exec pol (KMOVWrk RAX k) next c ->
  MT.masks s k = Some x -> go f (with_eax s x (MT.flags s)) -> reaches c m.
Proof.
  intros St Mx H.
  eapply (sim_step n _ _ _ c (with_pc (set_reg c RAX (bits_value 16 (kbit c k))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  destruct (inv_masks Iv k x Mx) as [B K].
  apply (inv_scalar pc _ f s c).
  - exact Iv.
  - rewrite Next. reflexivity.
  - intros g G. rewrite reg_with_pc. apply reg_set_reg_other. exact (fun E => G (eq_sym E)).
  - same.
  - same.
  - same.
  - intros a A. injection A as <-. split; [exact B|].
    rewrite reg_with_pc, reg_set_reg_same, (kbits_mval s c k x B K).
    apply w64_small. pose proof (mval_range s x B). lia.
  - apply (flags_zf s c); [reflexivity|keep Iv].
Qed.

Lemma case_cmp imm x :
  Guard.step permissions pol c = exec pol (ALUri Cmp W32 RAX imm ImmAcc) next c -> valid (ALUri Cmp W32 RAX imm ImmAcc) = true ->
  MT.eax s = Some x -> go f (with_flags s (MT.EaxCompare x imm)) -> reaches c m.
Proof.
  intros St V Ex H.
  eapply (sim_step n _ _ _ c (with_pc (set_flags c
           (Some ((reg c RAX mod 2^32 - imm mod 2^32) mod 2^32 =? 0))
           (Some (reg c RAX mod 2^32 <? imm mod 2^32))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  destruct (inv_eax Iv x Ex) as [B R].
  apply (inv_scalar pc _ f s c).
  - exact Iv.
  - rewrite Next. reflexivity.
  - same.
  - same.
  - same.
  - same.
  - intros a A. exact (inv_eax Iv a A).
  - split; [exact B|]. cbn [zf with_pc set_flags]. rewrite R. f_equal.
    apply cmp32; [exact (mval_range s x B)|exact (valid_cmp imm V)].
Qed.

Lemma case_xor_eax :
  Guard.step permissions pol c = exec pol (ALUrr Xor W32 RAX RAX) next c ->
  go f (with_eax s (MT.Lit 0) (MT.MaskTest (MT.Lit 0))) -> reaches c m.
Proof.
  intros St H.
  eapply (sim_step n _ _ _ c (with_pc (set_flags (set_reg c RAX (Z.lxor (reg c RAX) (reg c RAX) mod 2^32))
           (Some (Z.lxor (reg c RAX) (reg c RAX) mod 2^32 =? 0)) (Some false)) next) m IH);
    [rewrite St; reflexivity| |exact H].
  assert (B0 : bitwise s (MT.Lit 0)) by (split; [reflexivity|intros; now left]).
  rewrite Z.lxor_nilpotent.
  apply (inv_scalar pc _ f s c).
  - exact Iv.
  - rewrite Next. reflexivity.
  - intros g G. rewrite reg_with_pc, reg_set_flags. apply reg_set_reg_other. exact (fun E => G (eq_sym E)).
  - same.
  - same.
  - same.
  - intros a A. injection A as <-. split; [exact B0|]. reflexivity.
  - split; [exact B0|]. reflexivity.
Qed.

Lemma case_jmp short rel :
  Guard.step permissions pol c = exec pol (JMP short rel) next c ->
  MT.result (walk n rows images bottom entry (pc + Z.of_nat len + rel) f s) inp ini = Some m -> reaches c m.
Proof.
  intros St H. eapply (sim_step n _ _ _ c (with_pc c (next + rel)) m IH); [rewrite St; reflexivity| |exact H].
  apply (inv_jump pc); [exact Iv|unfold next; ring].
Qed.


Lemma case_jne_eq rel a imm :
  Guard.step permissions pol c = exec pol (JCC CondNE true rel) next c -> MT.cmp s = Some (a, imm) ->
  (MT.mask_value (rev (MT.reversed s)) a inp ini =? imm) = true -> go f s -> reaches c m.
Proof.
  intros St Cm E H. pose proof (cmp_zf pc f s c a imm Iv Cm) as Z.
  eapply (sim_step n _ _ _ c (with_pc c next) m IH); [|apply (inv_jump pc); [exact Iv|exact Next]|exact H].
  rewrite St. cbn [exec holds]. rewrite Z. change (mval s a =? imm) with (MT.mask_value (rev (MT.reversed s)) a inp ini =? imm).
  rewrite E. reflexivity.
Qed.

Lemma case_jne_ne rel a imm :
  Guard.step permissions pol c = exec pol (JCC CondNE true rel) next c -> MT.cmp s = Some (a, imm) ->
  (MT.mask_value (rev (MT.reversed s)) a inp ini =? imm) = false ->
  MT.result (walk n rows images bottom entry (pc + Z.of_nat len + rel) f s) inp ini = Some m -> reaches c m.
Proof.
  intros St Cm E H. pose proof (cmp_zf pc f s c a imm Iv Cm) as Z.
  eapply (sim_step n _ _ _ c (with_pc c (next + rel)) m IH); [| |exact H].
  - rewrite St. cbn [exec holds]. rewrite Z.
    change (mval s a =? imm) with (MT.mask_value (rev (MT.reversed s)) a inp ini =? imm).
    rewrite E. reflexivity.
  - apply (inv_jump pc); [exact Iv|unfold next; ring].
Qed.

Lemma case_je_eq rel a imm :
  Guard.step permissions pol c = exec pol (JCC CondE false rel) next c -> MT.cmp s = Some (a, imm) ->
  (MT.mask_value (rev (MT.reversed s)) a inp ini =? imm) = true ->
  MT.result (walk n rows images bottom entry (pc + Z.of_nat len + rel) f s) inp ini = Some m -> reaches c m.
Proof.
  intros St Cm E H. pose proof (cmp_zf pc f s c a imm Iv Cm) as Z.
  eapply (sim_step n _ _ _ c (with_pc c (next + rel)) m IH); [| |exact H].
  - rewrite St. cbn [exec holds]. rewrite Z.
    change (mval s a =? imm) with (MT.mask_value (rev (MT.reversed s)) a inp ini =? imm).
    rewrite E. reflexivity.
  - apply (inv_jump pc); [exact Iv|unfold next; ring].
Qed.

Lemma case_je_ne rel a imm :
  Guard.step permissions pol c = exec pol (JCC CondE false rel) next c -> MT.cmp s = Some (a, imm) ->
  (MT.mask_value (rev (MT.reversed s)) a inp ini =? imm) = false -> go f s -> reaches c m.
Proof.
  intros St Cm E H. pose proof (cmp_zf pc f s c a imm Iv Cm) as Z.
  eapply (sim_step n _ _ _ c (with_pc c next) m IH); [|apply (inv_jump pc); [exact Iv|exact Next]|exact H].
  rewrite St. cbn [exec holds]. rewrite Z. change (mval s a =? imm) with (MT.mask_value (rev (MT.reversed s)) a inp ini =? imm).
  rewrite E. reflexivity.
Qed.

Lemma case_zeroupper :
  Guard.step permissions pol c = exec pol VZEROUPPER next c -> go f (upper_cleared s) -> reaches c m.
Proof.
  intros St H.
  eapply (sim_step n _ _ _ c (with_pc (State (State.pc c) (gprs c)
           (fun z j => if (z <? 16)%nat && (2 <=? j)%nat then 0 else vecs c z j)
           (kmasks c) (zf c) (cf c) (mem c)) next) m IH); [rewrite St; reflexivity| |exact H].
  constructor.
  - rewrite Next. reflexivity.
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - intro z. cbn [upper_cleared MT.regs MT.count]. destruct (z <? 16)%nat; [cbn [CF.earlier]|]; exact (inv_scope Iv z).
  - intros z j J. pose proof (inv_lanes Iv z j J) as L. unfold lane in *. cbn [with_pc vecs upper_cleared MT.regs].
    destruct (Nat.ltb_spec z 16); cbn [andb]; [|exact L].
    change (val (upper_cleared s) j (MT.UpperCleared (MT.regs s z)))
      with (if (j <? 2)%nat then val s j (MT.regs s z) else 0).
    destruct (Nat.leb_spec 2 j).
    + replace (j <? 2)%nat with false by (symmetry; apply Nat.ltb_ge; lia). reflexivity.
    + replace (j <? 2)%nat with true by (symmetry; apply Nat.ltb_lt; lia). exact L.
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - keep Iv.
  - keep Iv.
Qed.

(* Frame operations. The next state's frame check bounds the new stack
   pointer. *)
Hypothesis Chk : bottom <= MT.sp f <= entry /\ MT.sp f mod 8 = 0.

Lemma case_vstore dd src :
  Guard.step permissions pol c = exec pol (VMOVstore false (Mem RSP None dd) O src) next c ->
  (MT.sp f <=? MT.sp f + disp_value 64 dd) && (MT.sp f + disp_value 64 dd + 64 <=? entry) &&
    ((MT.sp f + disp_value 64 dd) mod 8 =? 0) = true ->
  go (MT.write_vec f (MT.sp f + disp_value 64 dd) (MT.regs s src)) s -> reaches c m.
Proof.
  intros St Ok H. set (a := MT.sp f + disp_value 64 dd) in *.
  apply andb_true_iff in Ok as [Ok M]. apply andb_true_iff in Ok as [P Q].
  apply Z.leb_le in P. apply Z.leb_le in Q. apply Z.eqb_eq in M.
  assert (Ea : ea c 64 next (Mem RSP None dd) = at_ a).
  { cbn [ea]. rewrite Z.add_0_r, (inv_rsp Iv). unfold a.
    replace (at_ (MT.sp f) + disp_value 64 dd) with (at_ (MT.sp f + disp_value 64 dd)) by (unfold at_; ring).
    apply w64_at. lia. }
  set (t := with_mem c (write_mem (mem c) (at_ a) (Z.of_nat 64) (vbytes (lane c src)))).
  assert (Sto : store pol c (at_ a) 64 (vbytes (lane c src)) = Some t)
    by (apply store_window; change (Z.of_nat 64) with 64; lia).
  eapply (sim_step n _ _ _ c (with_pc t next) m IH); [|apply with_flags_same|exact H].
  { rewrite St. change (exec pol (VMOVstore false (Mem RSP None dd) 0 src) next c)
      with (option_map (fun t => with_pc t next) (store pol c (ea c 64 next (Mem RSP None dd)) 64 (vbytes (lane c src)))).
    rewrite Ea, Sto. reflexivity. }
  apply (inv_frame pc _ f _ s _ c).
  - exact Iv.
  - apply (flags_zf s c); [reflexivity|keep Iv].
  - rewrite Next. reflexivity.
  - keep Iv.
  - keep Iv.
  - same.
  - same.
  - same.
  - intros x sl Sx. destruct (write_vec_stack _ _ _ _ _ Sx) as [[j [J [-> ->]]]|[N Old]].
    + split; [lia|]. split.
      { replace (a + 8 * Z.of_nat j) with (a + Z.of_nat j * 8) by ring. rewrite Z.mod_add by lia. exact M. }
      cbn [slot_ok]. split; [exact (inv_scope Iv src)|split; [exact J|]].
      replace (at_ (a + 8 * Z.of_nat j)) with (at_ a + 8 * Z.of_nat j) by (unfold at_; ring).
      rewrite load_with_pc, (load_store_lanes _ _ _ _ _ j Sto J), w64_lane. exact (inv_lanes Iv src j J).
    + destruct (inv_slots Iv x sl Old) as [B [Mx O]]. split; [exact B|split; [exact Mx|]].
      apply (slot_mem s t); [intros; reflexivity|].
      apply (slot_store s c t a 64 _ x sl Sto); [|exact O]. exact (apart8 a x M Mx N).
  - intros x W. exact (store_kept c t _ _ _ Sto x W).
Qed.

Lemma push_store v : bottom <= MT.sp f - 8 ->
  w64 (reg c RSP - 8) = at_ (MT.sp f - 8) /\
  store pol c (at_ (MT.sp f - 8)) 8 (byte_of v) =
    Some (with_mem c (write_mem (mem c) (at_ (MT.sp f - 8)) (Z.of_nat 8) (byte_of v))).
Proof.
  intro B. split.
  - rewrite (inv_rsp Iv). replace (at_ (MT.sp f) - 8) with (at_ (MT.sp f - 8)) by (unfold at_; ring).
    apply w64_at. lia.
  - apply store_window; change (Z.of_nat 8) with 8; lia.
Qed.

Lemma pushed_slots t sl v : store pol c (at_ (MT.sp f - 8)) 8 (byte_of v) = Some t ->
  bottom <= MT.sp f - 8 -> slot_ok s t (MT.sp f - 8) sl ->
  forall x sl', MT.stack (MT.push f sl) x = Some sl' ->
    bottom <= x <= entry /\ x mod 8 = 0 /\ slot_ok s t x sl'.
Proof.
  intros Sto B New x sl' Sx. cbn [MT.push MT.stack] in Sx. unfold MT.write_slot in Sx.
  destruct (Z.eqb_spec x (MT.sp f - 8)) as [->|N].
  - injection Sx as <-. split; [lia|split; [|exact New]].
    replace (MT.sp f - 8) with (MT.sp f + (-1) * 8) by ring. rewrite Z.mod_add by lia. apply Chk.
  - destruct (inv_slots Iv x sl' Sx) as [Bx [Mx O]]. split; [exact Bx|split; [exact Mx|]].
    apply (slot_store s c t (MT.sp f - 8) 8 _ x sl' Sto); [|exact O].
    assert (Ms : (MT.sp f - 8) mod 8 = 0)
      by (replace (MT.sp f - 8) with (MT.sp f + (-1) * 8) by ring; rewrite Z.mod_add by lia; apply Chk).
    destruct (apart_one _ _ Ms Mx N); lia.
Qed.

Lemma case_push :
  Guard.step permissions pol c = exec pol (PUSH RBP) next c -> MT.bp f = None ->
  go (MT.push f MT.SavedBP) s -> reaches c m.
Proof.
  intros St Bp H. pose proof (walk_check _ _ _ _ _ H) as [B _]. cbn [MT.push MT.sp] in B.
  destruct (push_store (reg c RBP) ltac:(lia)) as [Sp Sto].
  set (t := with_mem c (write_mem (mem c) (at_ (MT.sp f - 8)) (Z.of_nat 8) (byte_of (reg c RBP)))) in Sto.
  eapply (sim_step n _ _ _ c (with_pc (set_reg t RSP (w64 (reg c RSP - 8))) next) m IH);
    [|apply with_flags_same|exact H].
  { rewrite St. change (exec pol (PUSH RBP) next c) with
      (option_map (fun t => with_pc t next) (option_map (fun t => set_reg t RSP (w64 (reg c RSP - 8)))
        (store pol c (w64 (reg c RSP - 8)) 8 (byte_of (reg c RBP))))).
    rewrite Sp, Sto. reflexivity. }
  pose proof (inv_rbp Iv) as R0. unfold bp_ok in R0. rewrite Bp in R0.
  apply (inv_frame pc _ f _ s _ c).
  - exact Iv.
  - apply (flags_zf s c); [reflexivity|keep Iv].
  - rewrite Next. reflexivity.
  - rewrite reg_with_pc, reg_set_reg_same, Sp. apply w64_at. cbn [MT.push MT.sp]. lia.
  - unfold bp_ok. cbn [MT.push MT.bp]. rewrite Bp, reg_with_pc, reg_set_reg_other by discriminate. exact R0.
  - intros g A _. rewrite reg_with_pc, reg_set_reg_other by (intro E; apply A; exact (eq_sym E)). reflexivity.
  - same.
  - same.
  - apply (pushed_slots _ _ (reg c RBP) Sto); [lia|]. cbn [slot_ok].
    rewrite (load_store8 _ _ _ _ _ Sto), w64_reg. exact R0.
  - intros x W. exact (store_kept c t _ _ _ Sto x W).
Qed.

Lemma case_call rel :
  Guard.step permissions pol c = exec pol (CALL rel) next c ->
  MT.result (walk n rows images bottom entry (pc + Z.of_nat len + rel)
    (MT.push f (MT.CodePC (pc + Z.of_nat len))) s) inp ini = Some m -> reaches c m.
Proof.
  intros St H. pose proof (walk_check _ _ _ _ _ H) as [B _]. cbn [MT.push MT.sp] in B.
  destruct (push_store next ltac:(lia)) as [Sp Sto].
  set (t := with_mem c (write_mem (mem c) (at_ (MT.sp f - 8)) (Z.of_nat 8) (byte_of next))) in Sto.
  eapply (sim_step n _ _ _ c (with_pc (set_reg t RSP (w64 (reg c RSP - 8))) (next + rel)) m IH);
    [|apply with_flags_same|exact H].
  { rewrite St. change (exec pol (CALL rel) next c) with
      (option_map (fun t => with_pc t (next + rel)) (option_map (fun t => set_reg t RSP (w64 (reg c RSP - 8)))
        (store pol c (w64 (reg c RSP - 8)) 8 (byte_of next)))).
    rewrite Sp, Sto. reflexivity. }
  apply (inv_frame pc _ f _ s _ c).
  - exact Iv.
  - apply (flags_zf s c); [reflexivity|keep Iv].
  - rewrite rip_with_pc. f_equal. unfold next. ring.
  - rewrite reg_with_pc, reg_set_reg_same, Sp. apply w64_at. cbn [MT.push MT.sp]. lia.
  - pose proof (inv_rbp Iv) as R0. unfold bp_ok in *. cbn [MT.push MT.bp].
    rewrite reg_with_pc, reg_set_reg_other by discriminate. exact R0.
  - intros g A _. rewrite reg_with_pc, reg_set_reg_other by (intro E; apply A; exact (eq_sym E)). reflexivity.
  - same.
  - same.
  - apply (pushed_slots _ _ next Sto); [lia|]. cbn [slot_ok].
    rewrite (load_store8 _ _ _ _ _ Sto). unfold next. f_equal. ring.
  - intros x W. exact (store_kept c t _ _ _ Sto x W).
Qed.

Lemma case_set_bp :
  Guard.step permissions pol c = exec pol (MOVrr W64 RBP RSP) next c ->
  go (MT.Frame (MT.sp f) (Some (MT.sp f)) (MT.stack f)) s -> reaches c m.
Proof.
  intros St H.
  eapply (sim_step n _ _ _ c (with_pc (set_reg c RBP (trunc 64 (reg c RSP))) next) m IH);
    [rewrite St; reflexivity|apply with_flags_same|exact H].
  apply (inv_frame pc _ f _ s _ c).
  - exact Iv.
  - apply (flags_zf s c); [reflexivity|keep Iv].
  - rewrite Next. reflexivity.
  - rewrite reg_with_pc, reg_set_reg_other by discriminate. keep Iv.
  - unfold bp_ok. cbn [MT.bp MT.sp]. rewrite reg_with_pc, reg_set_reg_same.
    unfold trunc. fold (w64 (reg c RSP)). rewrite !w64_reg. keep Iv.
  - intros g _ B. rewrite reg_with_pc, reg_set_reg_other by (intro E; apply B; exact (eq_sym E)). reflexivity.
  - same.
  - same.
  - intros x sl Sx. destruct (inv_slots Iv x sl Sx) as [Bx [Mx O]]. split; [exact Bx|split; [exact Mx|]].
    apply (slot_mem s c); [intros; reflexivity|exact O].
  - intros x _. reflexivity.
Qed.

Lemma case_restore_sp z :
  Guard.step permissions pol c = exec pol (MOVrr W64 RSP RBP) next c -> MT.bp f = Some z ->
  go (MT.Frame z (Some z) (MT.stack f)) s -> reaches c m.
Proof.
  intros St Bp H.
  eapply (sim_step n _ _ _ c (with_pc (set_reg c RSP (trunc 64 (reg c RBP))) next) m IH);
    [rewrite St; reflexivity|apply with_flags_same|exact H].
  pose proof (inv_rbp Iv) as R0. unfold bp_ok in R0. rewrite Bp in R0.
  apply (inv_frame pc _ f _ s _ c).
  - exact Iv.
  - apply (flags_zf s c); [reflexivity|keep Iv].
  - rewrite Next. reflexivity.
  - rewrite reg_with_pc, reg_set_reg_same. unfold trunc. fold (w64 (reg c RBP)). rewrite !w64_reg. exact R0.
  - unfold bp_ok. cbn [MT.bp]. rewrite reg_with_pc, reg_set_reg_other by discriminate. exact R0.
  - intros g A _. rewrite reg_with_pc, reg_set_reg_other by (intro E; apply A; exact (eq_sym E)). reflexivity.
  - same.
  - same.
  - intros x sl Sx. destruct (inv_slots Iv x sl Sx) as [Bx [Mx O]]. split; [exact Bx|split; [exact Mx|]].
    apply (slot_mem s c); [intros; reflexivity|exact O].
  - intros x _. reflexivity.
Qed.

Lemma case_align :
  Guard.step permissions pol c = exec pol (ALUri And W64 RSP (-64) Imm8) next c ->
  go (MT.Frame (MT.sp f - MT.sp f mod 64) (MT.bp f) (MT.stack f))
     (with_flags s (MT.AlignedStack (MT.sp f - MT.sp f mod 64))) -> reaches c m.
Proof.
  intros St H. pose proof (walk_check _ _ _ _ _ H) as [B _]. cbn [MT.sp] in B.
  set (v := Z.land (reg c RSP) (-64) mod 2^64).
  eapply (sim_step n _ _ _ c (with_pc (set_flags (set_reg c RSP v) (Some (v =? 0)) (Some false)) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_frame pc _ f _ s _ c).
  - exact Iv.
  - exact Logic.I.
  - rewrite Next. reflexivity.
  - rewrite reg_with_pc, reg_set_flags, reg_set_reg_same. unfold v. rewrite (inv_rsp Iv), Alignment.and_rsp_64.
    rewrite (at_mod _ 64) by (right; reflexivity).
    replace (at_ (MT.sp f) - MT.sp f mod 64) with (at_ (MT.sp f - MT.sp f mod 64)) by (unfold at_; ring).
    pose proof (at_range _ B). pose proof top_range. rewrite (Z.mod_small (at_ _)) by lia. apply w64_at. exact B.
  - pose proof (inv_rbp Iv) as R0. unfold bp_ok in *. cbn [MT.bp].
    rewrite reg_with_pc, reg_set_flags, reg_set_reg_other by discriminate. exact R0.
  - intros g A _. rewrite reg_with_pc, reg_set_flags, reg_set_reg_other by (intro E; apply A; exact (eq_sym E)).
    reflexivity.
  - same.
  - same.
  - intros x sl Sx. destruct (inv_slots Iv x sl Sx) as [Bx [Mx O]]. split; [exact Bx|split; [exact Mx|]].
    apply (slot_mem s c); [intros; reflexivity|exact O].
  - intros x _. reflexivity.
Qed.

Lemma case_sub_sp imm :
  Guard.step permissions pol c = exec pol (ALUri Sub W64 RSP imm Imm32) next c ->
  go (MT.Frame (MT.sp f - imm) (MT.bp f) (MT.stack f)) (with_flags s (MT.SubtractedStack (MT.sp f) imm)) ->
  reaches c m.
Proof.
  intros St H. pose proof (walk_check _ _ _ _ _ H) as [B _]. cbn [MT.sp] in B.
  set (v := (reg c RSP mod 2^64 - imm mod 2^64) mod 2^64).
  eapply (sim_step n _ _ _ c (with_pc (set_flags (set_reg c RSP v) (Some (v =? 0))
           (Some (reg c RSP mod 2^64 <? imm mod 2^64))) next) m IH);
    [rewrite St; reflexivity| |exact H].
  apply (inv_frame pc _ f _ s _ c).
  - exact Iv.
  - exact Logic.I.
  - rewrite Next. reflexivity.
  - rewrite reg_with_pc, reg_set_flags, reg_set_reg_same. unfold v. rewrite <- Zminus_mod, (inv_rsp Iv).
    replace (at_ (MT.sp f) - imm) with (at_ (MT.sp f - imm)) by (unfold at_; ring).
    fold (w64 (at_ (MT.sp f - imm))). rewrite w64_idem. cbn [MT.sp]. apply w64_at. exact B.
  - pose proof (inv_rbp Iv) as R0. unfold bp_ok in *. cbn [MT.bp].
    rewrite reg_with_pc, reg_set_flags, reg_set_reg_other by discriminate. exact R0.
  - intros g A _. rewrite reg_with_pc, reg_set_flags, reg_set_reg_other by (intro E; apply A; exact (eq_sym E)).
    reflexivity.
  - same.
  - same.
  - intros x sl Sx. destruct (inv_slots Iv x sl Sx) as [Bx [Mx O]]. split; [exact Bx|split; [exact Mx|]].
    apply (slot_mem s c); [intros; reflexivity|exact O].
  - intros x _. reflexivity.
Qed.

Lemma case_pop :
  Guard.step permissions pol c = exec pol (POP RBP) next c -> MT.stack f (MT.sp f) = Some MT.SavedBP ->
  go (MT.Frame (MT.sp f + 8) None (MT.stack f)) s -> reaches c m.
Proof.
  intros St Sv H. pose proof (walk_check _ _ _ _ _ H) as [B _]. cbn [MT.sp] in B.
  destruct (inv_slots Iv _ _ Sv) as [_ [_ Sb]]. cbn [slot_ok] in Sb.
  eapply (sim_step n _ _ _ c (with_pc (set_reg (set_reg c RSP (w64 (reg c RSP + 8))) RBP
           (load 8 c (reg c RSP))) next) m IH);
    [rewrite St; reflexivity|apply with_flags_same|exact H].
  apply (inv_frame pc _ f _ s _ c).
  - exact Iv.
  - apply (flags_zf s c); [reflexivity|keep Iv].
  - rewrite Next. reflexivity.
  - rewrite reg_with_pc, reg_set_reg_other, reg_set_reg_same by discriminate. rewrite w64_idem, (inv_rsp Iv).
    replace (at_ (MT.sp f) + 8) with (at_ (MT.sp f + 8)) by (unfold at_; ring). apply w64_at. exact B.
  - unfold bp_ok. cbn [MT.bp]. rewrite reg_with_pc, reg_set_reg_same, (inv_rsp Iv), Sb. apply w64_reg.
  - intros g A D. rewrite reg_with_pc, !reg_set_reg_other by (intro E; first [exact (A (eq_sym E))|exact (D (eq_sym E))]).
    reflexivity.
  - same.
  - same.
  - intros x sl Sx. destruct (inv_slots Iv x sl Sx) as [Bx [Mx O]]. split; [exact Bx|split; [exact Mx|]].
    apply (slot_mem s c); [intros; reflexivity|exact O].
  - intros x _. reflexivity.
Qed.

Lemma case_ret p :
  Guard.step permissions pol c = exec pol RET next c -> MT.stack f (MT.sp f) = Some (MT.CodePC p) ->
  MT.result (walk n rows images bottom entry p (MT.pop f) s) inp ini = Some m -> reaches c m.
Proof.
  intros St Sv H. pose proof (walk_check _ _ _ _ _ H) as [B _]. cbn [MT.pop MT.sp] in B.
  destruct (inv_slots Iv _ _ Sv) as [_ [_ Sp]]. cbn [slot_ok] in Sp.
  eapply (sim_step n _ _ _ c (with_pc (set_reg c RSP (w64 (reg c RSP + 8))) (load 8 c (reg c RSP))) m IH);
    [rewrite St; reflexivity|apply with_flags_same|exact H].
  apply (inv_frame pc _ f _ s _ c).
  - exact Iv.
  - apply (flags_zf s c); [reflexivity|keep Iv].
  - rewrite rip_with_pc, (inv_rsp Iv), Sp. apply w64_idem.
  - rewrite reg_with_pc, reg_set_reg_same, (inv_rsp Iv), w64_idem. cbn [MT.pop MT.sp].
    replace (at_ (MT.sp f) + 8) with (at_ (MT.sp f + 8)) by (unfold at_; ring). apply w64_at. exact B.
  - pose proof (inv_rbp Iv) as R0. unfold bp_ok in *. cbn [MT.pop MT.bp].
    rewrite reg_with_pc, reg_set_reg_other by discriminate. exact R0.
  - intros g A _. rewrite reg_with_pc, reg_set_reg_other by (intro E; apply A; exact (eq_sym E)). reflexivity.
  - same.
  - same.
  - intros x sl Sx. destruct (inv_slots Iv x sl Sx) as [Bx [Mx O]]. split; [exact Bx|split; [exact Mx|]].
    apply (slot_mem s c); [intros; reflexivity|exact O].
  - intros x _. reflexivity.
Qed.

Lemma case_exit a :
  Guard.step permissions pol c = exec pol RET next c -> MT.stack f (MT.sp f) = Some MT.CallerPC -> MT.bp f = None ->
  MT.eax s = Some a -> (MT.sp f =? entry) = true ->
  Some (MT.mask_value (rev (MT.reversed s)) a inp ini) = Some m -> reaches c m.
Proof.
  intros St _ Bp Ea E H. apply Z.eqb_eq in E. injection H as <-.
  exists 1%nat, (with_pc (set_reg c RSP (w64 (reg c RSP + 8))) (load 8 c (reg c RSP))).
  split; [cbn [Guard.run]; rewrite St; reflexivity|].
  assert (Rsp : reg c RSP = top) by (rewrite (inv_rsp Iv), E; unfold at_; ring).
  destruct (inv_eax Iv a Ea) as [_ Rax].
  pose proof (inv_rbp Iv) as R0. unfold bp_ok in R0. rewrite Bp in R0.
  split; [|split; [|split; [|split]]].
  - rewrite rip_with_pc, Rsp, w64_small by apply load8_range.
    apply load_ext. intros i I. apply (inv_memory Iv). unfold writable_window.
    apply andb_false_iff. right. apply Z.ltb_ge. lia.
  - rewrite reg_with_pc, reg_set_reg_same, Rsp. apply w64_idem.
  - rewrite reg_with_pc, reg_set_reg_other by discriminate. exact Rax.
  - intros g A B. rewrite reg_with_pc, reg_set_reg_other by (intro Eq; apply B; exact (eq_sym Eq)).
    destruct (gpr_eqb g RBP) eqn:Gb; [apply gpr_eqb_eq in Gb; subst g; exact R0|].
    apply (inv_gpr Iv g A B). intro Eq. subst g. discriminate Gb.
  - intros x W. exact (inv_memory Iv x W).
Qed.
End Cases.

Ltac split_walk H :=
  repeat (cbn [MT.result] in H;
    match type of H with
    | MT.result MT.Fault _ _ = _ => discriminate H
    | None = _ => discriminate H
    | MT.result (match ?x with _ => _ end) _ _ = _ => destruct x eqn:?
    | MT.result (if ?x then _ else _) _ _ = _ => destruct x eqn:?
    end); cbn [MT.result] in H.

Lemma walk_sound n : sim n.
Proof.
  induction n as [|n IH]; intros pc f s c m Iv H; [discriminate H|].
  pose proof (walk_check _ _ _ _ _ H) as Chk.
  cbn [walk] in H.
  replace ((bottom <=? MT.sp f) && (MT.sp f <=? entry) && (MT.sp f mod 8 =? 0)) with true in H
    by (symmetry; apply andb_true_iff; split; [apply andb_true_iff; split; apply Z.leb_le|apply Z.eqb_eq]; lia).
  destruct (fetch images pc) as [[len i]|] eqn:F; [|discriminate H].
  pose proof (BlockAccess.fetched permissions pol slide images pc len i c
    (images_kept c (inv_memory Iv)) (BlockAccess.mapped_executable _ _) (inv_rip Iv) F) as Fetch.
  pose proof (fetch_valid images _ _ _ F) as V.
  destruct i; split_walk H; subst;
  match type of Fetch with ?Safety -> ?Tick => assert (St:Tick) by
    (apply Fetch;intros addr width Member;cbn [Guard.operand_reads tuple] in Member;
     first [contradiction|destruct Member as [Eq|[]];injection Eq as <- <-];
     first [rewrite (inv_rsp Iv);apply stack_span;pose proof (at_range _ (proj1 Chk));change (Z.of_nat 8) with 8;lia
           |eapply (literal_read pc len c);eassumption
           |match goal with Hm : option_map _ (literal images ?addr)=Some _ |- _ =>
              destruct (literal images addr) eqn:L;[eapply (literal_read pc len c);exact L|discriminate Hm] end
           |eapply (vload_span pc f s c _ _ _ (slide+pc+Z.of_nat len));[exact Iv|eassumption]
           |match goal with Hm : option_map _ (vload _ _ _ ?b ?d)=Some _ |- _ =>
              destruct (vload rows f s b d) as [y|] eqn:L;[eapply (vload_span pc f s c _ _ _ (slide+pc+Z.of_nat len));eassumption|discriminate Hm] end]) end;
  first
    [ eapply case_vmov_reg; eassumption
    | eapply case_xor_self; eassumption
    | eapply case_vbin_reg; eassumption
    | eapply case_vbin_mem; (eassumption || reflexivity)
    | eapply case_vbin_rip; (eassumption || reflexivity)
    | eapply case_shift_left; eassumption
    | eapply case_shift_right; eassumption
    | eapply case_vmov_mem; eassumption
    | eapply case_broadcast; eassumption
    | eapply case_cmpeq; eassumption
    | eapply case_cmplt; eassumption
    | eapply case_kor; eassumption
    | eapply case_kortest; eassumption
    | eapply case_kmov; eassumption
    | eapply case_cmp; eassumption
    | eapply case_xor_eax; eassumption
    | eapply case_jmp; eassumption
    | eapply case_jne_eq; eassumption
    | eapply case_jne_ne; eassumption
    | eapply case_je_eq; eassumption
    | eapply case_je_ne; eassumption
    | eapply case_zeroupper; eassumption
    | eapply case_vstore; eassumption
    | eapply case_push; eassumption
    | eapply case_call; eassumption
    | eapply case_set_bp; eassumption
    | eapply case_restore_sp; eassumption
    | eapply case_align; eassumption
    | eapply case_sub_sp; eassumption
    | eapply case_pop; eassumption
    | eapply case_ret; eassumption
    | eapply case_exit; eassumption ].
Qed.

(* The walker's initial frame and data describe the entry state. *)
Lemma inv_initial start : rip s0 = w64 (slide + start) ->
  inv start (MT.initial_frame entry) MT.initial_data s0.
Proof.
  intro R. pose proof entry_range. constructor.
  - exact R.
  - unfold at_, top. cbn [MT.initial_frame MT.sp]. ring.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - discriminate.
  - discriminate.
  - exact Logic.I.
  - intros x sl Sx. cbn [MT.initial_frame MT.stack] in Sx. unfold MT.write_slot in Sx.
    destruct (Z.eqb_spec x entry) as [->|]; [|discriminate]. injection Sx as <-.
    split; [unfold bottom; lia|split; [|reflexivity]].
    unfold entry. replace (8 + 16 * Z.of_nat pad) with ((1 + 2 * Z.of_nat pad) * 8) by ring.
    apply Z.mod_mul. lia.
  - reflexivity.
Qed.

(* A routine whose trace has a result runs on the core machine, storing
   only into the [depth] bytes below the stack top, and returns that result
   in RAX to the caller with the stack pointer and every other general
   register restored. *)
Theorem trace_sound fuel start m : rip s0 = w64 (slide + start) ->
  MT.result (routine fuel depth rows pad images start) inp ini = Some m ->
  exists k c, Guard.run permissions pol k s0 = Some c /\ returned c m.
Proof. intros R H. exact (walk_sound fuel start _ _ s0 m (inv_initial start R) H). Qed.

End Sound.

(* A routine placed in a core state: entered at [start] in images loaded at
   [slide], with [depth] bytes of private stack below a stack top [pad]
   words above a 64-byte boundary, and with the images and the input rows at
   RSI and RDI in the address space and outside that stack. *)
Record placed (s0 : state) (slide : Z) (images : list image) (rows : nat -> nat) (pad : nat)
    (depth start : Z) : Prop := Placed {
  placed_pad : (pad < 4)%nat;
  placed_rip : rip s0 = w64 (slide + start);
  placed_top : top s0 mod 64 = entry pad;
  placed_room : 0 <= depth <= top s0;
  placed_images : Images.images_ok slide images s0;
  placed_apart : forall a bs, In (a, bs) images -> forall k, (k < length bs)%nat ->
    writable_window s0 depth (slide + a + Z.of_nat k) = false;
  placed_rows : forall b, b = RSI \/ b = RDI ->
    reg s0 b + 64 * Z.of_nat (rows (gnum b)) <= 2^64 /\
    forall x, reg s0 b <= x < reg s0 b + 64 * Z.of_nat (rows (gnum b)) -> writable_window s0 depth x = false
}.

Theorem placed_return s0 slide images rows pad depth start fuel m :
  placed s0 slide images rows pad depth start ->
  MT.result (routine fuel depth rows pad images start) (inp s0) (ini s0) = Some m ->
  exists k c, Guard.run (permissions s0 slide images rows depth) (pol s0 depth) k s0 = Some c /\ returned s0 depth c m.
Proof.
  intros [Pad R Top Room Im Apart Rows] H.
  eapply (trace_sound s0 slide images rows pad depth Pad Top Room Im Apart); [|intros;apply Rows;assumption|exact R|exact H].
  intros b r j i B Rr J I. destruct (Rows b B) as [Fit Out].
  rewrite w64_small by (pose proof (reg_range s0 b); lia).
  apply Out. lia.
Qed.

(* Lane [j] of input row [r] is the qword at offset 8 * (8r + j) of the
   rows' base register, if the row lies in the address space. *)
Lemma inp_row s0 b r j : reg s0 (gn b) + 64 * Z.of_nat (S r) <= 2^64 ->
  inp s0 j b r = load 8 s0 (reg s0 (gn b) + 8 * Z.of_nat (r * 8 + j)).
Proof.
  intro F. unfold inp. pose proof (reg_range s0 (gn b)).
  rewrite w64_small by lia. f_equal. lia.
Qed.
