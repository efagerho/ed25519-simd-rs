(* Lane arithmetic for a straight-line fragment of decoded core instructions.
   Base registers and memory come from the incoming core state. This bridge
   lets existing per-lane arithmetic proofs describe that very run. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.assembly.Instructions.
From Machine Require sym.assembly.ProgramLayout.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics BitWords Reads Memory Images BlockWalk.
Import ListNotations.
Local Open Scope Z_scope.

Definition operand s j b d :=
  vload s (w64 (reg s (ProgramLayout.gpr_nat b) + d)) j.

Definition nonvector (s t : state) :=
  gprs t = gprs s /\ kmasks t = kmasks s /\ zf t = zf s /\ cf t = cf s /\ mem t = mem s.

Lemma same_operand s t : nonvector s t -> forall j b d, operand t j b d = operand s j b d.
Proof.
  intros [G [_ [_ [_ M]]]] j b d. unfold operand, vload, reg. rewrite G. now apply load_mem_eq.
Qed.

Lemma step_kernel pol next s op i : to_core op = Some i ->
  exists t, exec pol i next s = Some t /\ nonvector s t /\ rip t = w64 next /\
  forall j z, lane t z j =
    put (fun r => lane s r j) (fst op) (bits (operand s j) (fun r => lane s r j) (fst op) (snd op)) z.
Proof.
  destruct op as [dst op]; destruct op; cbn [to_core]; intro E;
  try (unfold core_mem in E; destruct (gpr_of_num _) as [g|] eqn:G; [|discriminate]);
  injection E as <-; unfold core_vreg;
  repeat match goal with h : bool |- _ => destruct h end.
  all: eexists; split; [reflexivity|].
  all: split; [repeat split; reflexivity|].
  all: split; [reflexivity|].
  all: intros j z; rewrite lane_with_pc, lane_set_vec; unfold put; cbn [fst snd].
  all: rewrite (Nat.eqb_sym z dst); destruct (dst =? z)%nat; try reflexivity.
  all: cbn [fst snd masked enabled vsrc_value vbin_lane bits tuple ea];
    unfold operand, ProgramLayout.gpr_nat, Bits.vpsllq, Bits.vpsrlq,
      Bits.vpaddq, Bits.vpsubq, Bits.vpmullq;
    rewrite ?G, ?disp_value_for by lia; rewrite ?Z.add_0_r, ?low64_w64;
    try reflexivity; try apply w64_idem; try apply w64_madd52; apply w64_small;
    first [apply w64_range | apply load8_range | apply xor_word; apply w64_range |
           apply and_word; apply w64_range | apply shr_word; apply w64_range | apply w64_range].
Qed.

Definition corresponds ops (code:list BlockWalk.instruction) :=
  Forall2 (fun op ni => to_core op = Some (snd ni)) ops code.

Theorem execute_kernel pol slide ops code : corresponds ops code -> forall s off,
  rip s = w64 (slide + off) ->
  exists t, BlockWalk.execute pol slide off code s = Some t /\ nonvector s t /\
    rip t = w64 (slide + off + BlockWalk.bytes code) /\
    forall j z, lane t z j = Instructions.run (operand s j) ops (fun r => lane s r j) z.
Proof.
  induction 1 as [|[dst op] [n i] ops code Eq C IH]; intros s off PC.
  - exists s. split; [reflexivity|]. split; [repeat split|]. split; [now rewrite Z.add_0_r|reflexivity].
  - destruct (step_kernel pol (slide + off + Z.of_nat n) s _ i Eq) as [u [E [Fr [P L]]]].
    assert (Pu : rip u = w64 (slide + (off + Z.of_nat n))) by (rewrite P; f_equal; ring).
    destruct (IH u _ Pu) as [t [Run [Ft [End Out]]]].
    exists t. split.
    + cbn [BlockWalk.execute]. rewrite PC, Z.eqb_refl, E. exact Run.
    + split; [unfold nonvector in *; intuition congruence|].
      split; [rewrite End; unfold BlockWalk.bytes; cbn [fold_right fst]; f_equal; ring|].
      intros j z. rewrite Out. cbn [Instructions.run]. apply Instructions.run_ext.
      * intros; now apply same_operand.
      * exact (L j).
Qed.

Definition line op : BlockWalk.instruction := match to_core op with
  | Some i => (length (Encode.encode i),i) | None => (O,RET) end.
Definition has_core op := match to_core op with Some _ => true | None => false end.
Lemma lines_correspond ops : forallb has_core ops = true -> corresponds ops (map line ops).
Proof.
  induction ops as [|a r IH]; cbn; [constructor|].
  rewrite Bool.andb_true_iff. intros [H Tail]. constructor; [|now apply IH].
  unfold has_core in H. unfold line. destruct (to_core a); [reflexivity|discriminate].
Qed.

(* Only the base/displacement pairs actually read by the fragment need
   address witnesses. Registers without a memory use may hold any value. *)
Lemma run_reads ops l1 l2 : (forall b d, In (b,d) (Instructions.load_operands ops) -> l1 b d = l2 b d) ->
  forall r1 r2, (forall r, r1 r = r2 r) ->
  forall z, Instructions.run l1 ops r1 z = Instructions.run l2 ops r2 z.
Proof.
  induction ops as [|[dst op] rest IH]; intros M r1 r2 R z; [apply R|].
  cbn [Instructions.run]. apply IH.
  - intros b d U. apply M. cbn [Instructions.load_operands flat_map snd]. apply in_or_app; now right.
  - intro r. unfold put. destruct (dst =? r)%nat; [|apply R].
    destruct op; cbn [bits]; rewrite ?R; try reflexivity.
    all: rewrite M; [reflexivity|now left].
Qed.
