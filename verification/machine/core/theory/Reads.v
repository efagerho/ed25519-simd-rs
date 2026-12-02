(* What each canonical read returns after each state update. The equations
   form the rewrite database [reads]: [autorewrite with reads] pushes reads
   through a chain of updates. *)
From Coq Require Import ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics.
Local Open Scope Z_scope.

Lemma load_mem_eq n : forall s t a, mem s = mem t -> load n s a = load n t a.
Proof. intros s t a E. apply read_le_ext. intros; unfold byte; now rewrite E. Qed.

Section Updates.
Variables (s : state) (v : Z) (g h : gpr) (z y : nat) (f : nat -> Z) (b : nat -> bool)
          (k m : nat) (zo co : option bool) (memory : Z -> Z) (j : nat) (x : Z) (n : nat).

Lemma rip_with_pc : rip (with_pc s v) = w64 v. Proof. reflexivity. Qed.
Lemma reg_with_pc : reg (with_pc s v) h = reg s h. Proof. reflexivity. Qed.
Lemma lane_with_pc : lane (with_pc s v) y j = lane s y j. Proof. reflexivity. Qed.
Lemma kbit_with_pc : kbit (with_pc s v) m j = kbit s m j. Proof. reflexivity. Qed.
Lemma zf_with_pc : zf (with_pc s v) = zf s. Proof. reflexivity. Qed.
Lemma cf_with_pc : cf (with_pc s v) = cf s. Proof. reflexivity. Qed.
Lemma byte_with_pc : byte (with_pc s v) x = byte s x. Proof. reflexivity. Qed.
Lemma load_with_pc : load n (with_pc s v) x = load n s x. Proof. now apply load_mem_eq. Qed.

Lemma rip_set_reg : rip (set_reg s g v) = rip s. Proof. reflexivity. Qed.
Lemma lane_set_reg : lane (set_reg s g v) y j = lane s y j. Proof. reflexivity. Qed.
Lemma kbit_set_reg : kbit (set_reg s g v) m j = kbit s m j. Proof. reflexivity. Qed.
Lemma zf_set_reg : zf (set_reg s g v) = zf s. Proof. reflexivity. Qed.
Lemma cf_set_reg : cf (set_reg s g v) = cf s. Proof. reflexivity. Qed.
Lemma byte_set_reg : byte (set_reg s g v) x = byte s x. Proof. reflexivity. Qed.
Lemma load_set_reg : load n (set_reg s g v) x = load n s x. Proof. now apply load_mem_eq. Qed.

Lemma rip_set_vec : rip (set_vec s z f) = rip s. Proof. reflexivity. Qed.
Lemma reg_set_vec : reg (set_vec s z f) h = reg s h. Proof. reflexivity. Qed.
Lemma kbit_set_vec : kbit (set_vec s z f) m j = kbit s m j. Proof. reflexivity. Qed.
Lemma zf_set_vec : zf (set_vec s z f) = zf s. Proof. reflexivity. Qed.
Lemma cf_set_vec : cf (set_vec s z f) = cf s. Proof. reflexivity. Qed.
Lemma byte_set_vec : byte (set_vec s z f) x = byte s x. Proof. reflexivity. Qed.
Lemma load_set_vec : load n (set_vec s z f) x = load n s x. Proof. now apply load_mem_eq. Qed.

Lemma rip_set_mask : rip (set_mask s k b) = rip s. Proof. reflexivity. Qed.
Lemma reg_set_mask : reg (set_mask s k b) h = reg s h. Proof. reflexivity. Qed.
Lemma lane_set_mask : lane (set_mask s k b) y j = lane s y j. Proof. reflexivity. Qed.
Lemma zf_set_mask : zf (set_mask s k b) = zf s. Proof. reflexivity. Qed.
Lemma cf_set_mask : cf (set_mask s k b) = cf s. Proof. reflexivity. Qed.
Lemma byte_set_mask : byte (set_mask s k b) x = byte s x. Proof. reflexivity. Qed.
Lemma load_set_mask : load n (set_mask s k b) x = load n s x. Proof. now apply load_mem_eq. Qed.

Lemma rip_set_flags : rip (set_flags s zo co) = rip s. Proof. reflexivity. Qed.
Lemma reg_set_flags : reg (set_flags s zo co) h = reg s h. Proof. reflexivity. Qed.
Lemma lane_set_flags : lane (set_flags s zo co) y j = lane s y j. Proof. reflexivity. Qed.
Lemma kbit_set_flags : kbit (set_flags s zo co) m j = kbit s m j. Proof. reflexivity. Qed.
Lemma zf_set_flags : zf (set_flags s zo co) = zo. Proof. reflexivity. Qed.
Lemma cf_set_flags : cf (set_flags s zo co) = co. Proof. reflexivity. Qed.
Lemma byte_set_flags : byte (set_flags s zo co) x = byte s x. Proof. reflexivity. Qed.
Lemma load_set_flags : load n (set_flags s zo co) x = load n s x. Proof. now apply load_mem_eq. Qed.

Lemma rip_with_mem : rip (with_mem s memory) = rip s. Proof. reflexivity. Qed.
Lemma reg_with_mem : reg (with_mem s memory) h = reg s h. Proof. reflexivity. Qed.
Lemma lane_with_mem : lane (with_mem s memory) y j = lane s y j. Proof. reflexivity. Qed.
Lemma kbit_with_mem : kbit (with_mem s memory) m j = kbit s m j. Proof. reflexivity. Qed.
Lemma zf_with_mem : zf (with_mem s memory) = zf s. Proof. reflexivity. Qed.
Lemma cf_with_mem : cf (with_mem s memory) = cf s. Proof. reflexivity. Qed.

Lemma reg_set_reg_same : reg (set_reg s g v) g = w64 v.
Proof. rewrite reg_set_reg. unfold gpr_eqb. now rewrite Z.eqb_refl. Qed.
Lemma reg_set_reg_other : g <> h -> reg (set_reg s g v) h = reg s h.
Proof.
  intro N. rewrite reg_set_reg. destruct (gpr_eqb h g) eqn:E; [|reflexivity].
  apply gpr_eqb_eq in E. congruence.
Qed.
Lemma lane_set_vec_same : lane (set_vec s z f) z j = w64 (f j).
Proof. rewrite lane_set_vec. now rewrite Nat.eqb_refl. Qed.
Lemma lane_set_vec_other : y <> z -> lane (set_vec s z f) y j = lane s y j.
Proof. intro N. rewrite lane_set_vec. now rewrite (proj2 (Nat.eqb_neq y z) N). Qed.
Lemma kbit_set_mask_same : kbit (set_mask s k b) k j = (j <? 64)%nat && b j.
Proof. rewrite kbit_set_mask. now rewrite Nat.eqb_refl. Qed.
Lemma kbit_set_mask_other : m <> k -> kbit (set_mask s k b) m j = kbit s m j.
Proof. intro N. rewrite kbit_set_mask. now rewrite (proj2 (Nat.eqb_neq m k) N). Qed.

End Updates.

(* Derived updates. [set_zf] is [set_flags] with the carry kept, and
   [set_low_byte] is a [set_reg], so the equations above apply to them. *)
Lemma set_zf_flags s zo : set_zf s zo = set_flags s zo (cf s). Proof. reflexivity. Qed.
Lemma rip_set_low_byte s g v : rip (set_low_byte s g v) = rip s. Proof. reflexivity. Qed.
Lemma lane_set_low_byte s g v y j : lane (set_low_byte s g v) y j = lane s y j. Proof. reflexivity. Qed.
Lemma kbit_set_low_byte s g v m j : kbit (set_low_byte s g v) m j = kbit s m j. Proof. reflexivity. Qed.
Lemma zf_set_low_byte s g v : zf (set_low_byte s g v) = zf s. Proof. reflexivity. Qed.
Lemma cf_set_low_byte s g v : cf (set_low_byte s g v) = cf s. Proof. reflexivity. Qed.
Lemma byte_set_low_byte s g v x : byte (set_low_byte s g v) x = byte s x. Proof. reflexivity. Qed.
Lemma load_set_low_byte s g v n x : load n (set_low_byte s g v) x = load n s x. Proof. now apply load_mem_eq. Qed.
Lemma reg_set_low_byte_other s g v h : g <> h -> reg (set_low_byte s g v) h = reg s h.
Proof. apply reg_set_reg_other. Qed.
Lemma reg_set_low_byte_same s g v :
  reg (set_low_byte s g v) g = reg s g - reg s g mod 256 + v mod 256.
Proof.
  unfold set_low_byte. rewrite reg_set_reg_same. apply w64_small.
  pose proof (w64_range (gprs s g)) as R. fold (reg s g) in R.
  pose proof (Z.mod_pos_bound (reg s g) 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound v 256 ltac:(lia)).
  pose proof (Z.div_mod (reg s g) 256 ltac:(lia)).
  assert (reg s g / 256 < 2 ^ 56) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

(* Bytes after a memory update. *)
Lemma byte_with_mem s memory x : byte (with_mem s memory) x = memory x mod 256. Proof. reflexivity. Qed.
Lemma write_mem_in (memory : Z -> Z) (a size : Z) (p : Z -> Z) x :
  a <= x < a + size -> write_mem memory a size p x = p (x - a).
Proof.
  intro I. unfold write_mem.
  now rewrite (proj2 (Z.leb_le a x) (proj1 I)), (proj2 (Z.ltb_lt x (a + size)) (proj2 I)).
Qed.
Lemma write_mem_out (memory : Z -> Z) (a size : Z) (p : Z -> Z) x :
  x < a \/ a + size <= x -> write_mem memory a size p x = memory x.
Proof.
  intro O. unfold write_mem. destruct (Z.leb_spec a x), (Z.ltb_spec x (a + size)); try reflexivity; lia.
Qed.

Global Hint Rewrite rip_with_pc reg_with_pc lane_with_pc kbit_with_pc zf_with_pc cf_with_pc
  byte_with_pc load_with_pc rip_set_reg lane_set_reg kbit_set_reg zf_set_reg cf_set_reg
  byte_set_reg load_set_reg rip_set_vec reg_set_vec kbit_set_vec zf_set_vec cf_set_vec
  byte_set_vec load_set_vec rip_set_mask reg_set_mask lane_set_mask zf_set_mask cf_set_mask
  byte_set_mask load_set_mask rip_set_flags reg_set_flags lane_set_flags kbit_set_flags
  zf_set_flags cf_set_flags byte_set_flags load_set_flags rip_with_mem reg_with_mem
  lane_with_mem kbit_with_mem zf_with_mem cf_with_mem
  reg_set_reg_same lane_set_vec_same kbit_set_mask_same set_zf_flags
  rip_set_low_byte lane_set_low_byte kbit_set_low_byte zf_set_low_byte cf_set_low_byte
  byte_set_low_byte load_set_low_byte reg_set_low_byte_same byte_with_mem : reads.

(* Equations with a side condition fire only when it is immediate. *)
Global Hint Rewrite reg_set_reg_other reg_set_low_byte_other lane_set_vec_other kbit_set_mask_other
  using solve [assumption | discriminate | congruence | lia] : reads.
Global Hint Rewrite write_mem_in write_mem_out using lia : reads.
