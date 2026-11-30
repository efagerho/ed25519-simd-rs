(* Decoding inverts encoding.

   [decode] accepts a parser's candidate only after re-encoding it, so an
   accepted instruction is right by construction ([decode_sound]). This file
   proves the converse: the parser finds every valid instruction from its own
   encoding, whatever bytes follow. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Encode Decode.
From Machine.core.theory Require Import Basics.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_post_hook ::= Z.div_mod_to_equations.

(* Byte fields. *)
Lemma modrm_md md reg rm : 0 <= md < 4 -> 0 <= reg < 8 -> 0 <= rm < 8 ->
  modrm_byte md reg rm / 64 = md.
Proof. unfold modrm_byte; lia. Qed.
Lemma modrm_reg md reg rm : 0 <= md < 4 -> 0 <= reg < 8 -> 0 <= rm < 8 ->
  modrm_byte md reg rm / 8 mod 8 = reg.
Proof. unfold modrm_byte; lia. Qed.
Lemma modrm_rm md reg rm : 0 <= md < 4 -> 0 <= reg < 8 -> 0 <= rm < 8 ->
  modrm_byte md reg rm mod 8 = rm.
Proof. unfold modrm_byte; lia. Qed.
Lemma sib_sc sc index base : 0 <= sc < 4 -> 0 <= index < 8 -> 0 <= base < 8 ->
  sib_byte sc index base / 64 = sc.
Proof. unfold sib_byte; lia. Qed.
Lemma sib_index sc index base : 0 <= sc < 4 -> 0 <= index < 8 -> 0 <= base < 8 ->
  sib_byte sc index base / 8 mod 8 = index.
Proof. unfold sib_byte; lia. Qed.
Lemma sib_base sc index base : 0 <= sc < 4 -> 0 <= index < 8 -> 0 <= base < 8 ->
  sib_byte sc index base mod 8 = base.
Proof. unfold sib_byte; lia. Qed.

Lemma lo3_range n : 0 <= lo3 n < 8.
Proof. unfold lo3; lia. Qed.
Lemma scale_code_range s : 0 <= scale_code s < 4.
Proof. destruct s; cbn; lia. Qed.

(* Registers split into three low bits and extension bits, and rejoin. *)
Lemma gpr_join g : gpr_at (lo3 (gpr_num g) + 8 * b2z (bit3 (gpr_num g))) = Ret g.
Proof. destruct g; reflexivity. Qed.
Lemma join5 n : 0 <= n < 32 -> lo3 n + 8 * b2z (bit3 n) + 16 * b2z (bit4 n) = n.
Proof.
  intro N. unfold lo3, bit3, bit4, b2z.
  destruct (Z.eqb_spec (n / 8 mod 2) 1); destruct (Z.eqb_spec (n / 16 mod 2) 1); lia.
Qed.
Lemma join4 n : 0 <= n < 16 -> lo3 n + 8 * b2z (bit3 n) = n.
Proof. intro N. unfold lo3, bit3, b2z. destruct (Z.eqb_spec (n / 8 mod 2) 1); lia. Qed.

(* Immediates and displacements. *)
Lemma sext8_byte x : fits_signed 8 x = true -> sext 8 (x mod 256) = x.
Proof.
  unfold fits_signed, sext. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
  change (2 ^ (8 - 1)) with 128. change (2 ^ 8) with 256. intro X.
  destruct (Z.ltb_spec (x mod 256 mod 256) 128); lia.
Qed.
Lemma sext32_word x : fits_signed 32 x = true -> sext 32 (x mod 256 ^ 4) = x.
Proof.
  unfold fits_signed, sext. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
  change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296.
  change (256 ^ 4) with 4294967296. intro X.
  destruct (Z.ltb_spec (x mod 4294967296 mod 4294967296) 2147483648); lia.
Qed.
Lemma unsigned_word bits x : fits_unsigned bits x = true -> x mod 2 ^ bits = x.
Proof.
  unfold fits_unsigned. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. intro X. now apply Z.mod_small.
Qed.

Lemma parse_le n : forall x tl,
  parse (le n) (le_bytes n x ++ tl) = Some (x mod 256 ^ Z.of_nat n, tl).
Proof.
  induction n as [|n IH]; intros x tl.
  - cbn [le le_bytes app parse Z.of_nat]. now rewrite Z.pow_0_r, Z.mod_1_r.
  - cbn [le le_bytes app parse]. rewrite parse_bind, IH. cbn [parse]. f_equal. f_equal.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. symmetry. apply Z.rem_mul_r; lia.
Qed.
Lemma le_bind {B} n (f : Z -> ptree B) x tl :
  parse (bind (le n) f) (le_bytes n x ++ tl) = parse (f (x mod 256 ^ Z.of_nat n)) tl.
Proof. now rewrite parse_bind, parse_le. Qed.

(* Keep the building blocks folded while computing with closed numbers. *)
#[local] Arguments lo3 : simpl never.
#[local] Arguments bit3 : simpl never.
#[local] Arguments bit4 : simpl never.
#[local] Arguments modrm_byte : simpl never.
#[local] Arguments sib_byte : simpl never.
#[local] Arguments gpr_at : simpl never.
#[local] Arguments nat_at : simpl never.
#[local] Arguments le : simpl never.
#[local] Arguments le_bytes : simpl never.
#[local] Arguments sext : simpl never.
#[local] Arguments p_rm : simpl never.
#[local] Arguments enc_rm : simpl never.

Lemma gpr_join_sp base : lo3 (gpr_num base) = 4 ->
  gpr_at (4 + 8 * b2z (bit3 (gpr_num base))) = Ret base.
Proof. destruct base; cbv; congruence. Qed.
Lemma index_not_sp i : gpr_eqb i RSP = false ->
  (lo3 (gpr_num i) =? 4) && negb (bit3 (gpr_num i)) = false.
Proof. destruct i; cbv; congruence. Qed.
Lemma p_scale_code sc : p_scale (scale_code sc) = Ret sc.
Proof. destruct sc; reflexivity. Qed.

Lemma p_disp_enc {B} (f : disp -> ptree B) base d tl : valid_disp base d = true ->
  parse (bind (p_disp (disp_mode d)) f) (disp_bytes d ++ tl) = parse (f d) tl.
Proof.
  intro V. destruct d as [|x|x]; cbn [valid_disp disp_mode disp_bytes p_disp bind app parse].
  - reflexivity.
  - now rewrite sext8_byte.
  - rewrite !parse_bind, parse_le. cbn [bind parse]. now rewrite sext32_word.
Qed.

Definition rm_ok (rm : rmop) : bool :=
  match rm with RmReg n => (0 <=? n) && (n <? 32) | RmMem a => valid_addr a end.

Lemma disp_mode_range d : 0 <= disp_mode d < 4.
Proof. destruct d; cbn; lia. Qed.

Lemma p_rm_enc reg3 rm tl : 0 <= reg3 < 8 -> rm_ok rm = true ->
  parse (p_rm (rm_b rm) (rm_x rm)) (enc_rm reg3 rm ++ tl) = Some ((reg3, rm), tl).
Proof.
  intros G V. pose proof lo3_range as L3. pose proof disp_mode_range as DM.
  pose proof scale_code_range as SC.
  destruct rm as [n|[base index d|rel]]; cbn [rm_ok valid_addr] in V; unfold p_rm, enc_rm.
  - apply andb_true_iff in V as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
    cbn [app parse rm_b rm_x]. rewrite modrm_md, modrm_reg, modrm_rm by (auto; lia).
    cbn. now rewrite join5 by lia.
  - destruct index as [[i sc]|].
    + apply andb_true_iff in V as [NotSp V]. apply negb_true_iff in NotSp.
      cbn [app parse rm_b rm_x]. rewrite modrm_md, modrm_reg, modrm_rm by (auto; lia).
      replace (disp_mode d =? 3) with false by (destruct d; reflexivity).
      cbn [Z.eqb Pos.eqb parse]. rewrite sib_sc, sib_index, sib_base by auto.
      rewrite gpr_join, p_scale_code, index_not_sp, gpr_join by exact NotSp.
      cbn [bind]. now rewrite (p_disp_enc _ base) by exact V.
    + destruct (lo3 (gpr_num base) =? 4) eqn:B4.
      * cbn [app parse rm_b rm_x]. rewrite modrm_md, modrm_reg, modrm_rm by (auto; lia).
        replace (disp_mode d =? 3) with false by (destruct d; reflexivity).
        cbn [Z.eqb Pos.eqb parse]. rewrite sib_sc, sib_index, sib_base by lia.
        rewrite gpr_join_sp by now apply Z.eqb_eq.
        cbn [bind p_scale Z.eqb Pos.eqb andb negb]. now rewrite (p_disp_enc _ base) by exact V.
      * cbn [app parse rm_b rm_x]. rewrite modrm_md, modrm_reg, modrm_rm by (auto; lia).
        replace (disp_mode d =? 3) with false by (destruct d; reflexivity). rewrite B4.
        replace ((disp_mode d =? 0) && (lo3 (gpr_num base) =? 5)) with false.
        2:{ destruct d; cbn [valid_disp disp_mode] in *; try reflexivity.
            apply negb_true_iff in V. now rewrite V. }
        rewrite gpr_join. cbn [bind]. now rewrite (p_disp_enc _ base) by exact V.
  - cbn [app parse rm_b rm_x]. rewrite modrm_md, modrm_reg, modrm_rm by lia.
    cbn [Z.eqb Pos.eqb andb]. rewrite parse_bind, parse_le. cbn [parse]. now rewrite sext32_word.
Qed.

Lemma p_rm_bind {B} (f : Z * rmop -> ptree B) reg3 rm tl : 0 <= reg3 < 8 -> rm_ok rm = true ->
  parse (bind (p_rm (rm_b rm) (rm_x rm)) f) (enc_rm reg3 rm ++ tl) = parse (f (reg3, rm)) tl.
Proof. intros G V. now rewrite parse_bind, p_rm_enc. Qed.

(* Prefixes. *)
#[local] Arguments p_legacy : simpl never.
#[local] Arguments p_two_byte : simpl never.
#[local] Arguments p_vex : simpl never.
#[local] Arguments p_evex : simpl never.

(* An opcode byte that cannot be mistaken for a prefix. *)
Definition plain (op : Z) : bool :=
  negb (op =? 0x62) && negb (op =? 0xC5) && negb (op =? 0xC4) && negb (op =? 0x66) &&
  negb ((0x40 <=? op) && (op <? 0x50)).

Lemma legacy_head w r x b force op tl : plain op = true ->
  parse candidate (rex_opt w r x b force ++ op :: tl) = parse (p_legacy w r x b op) tl.
Proof.
  unfold plain. rewrite !andb_true_iff, !negb_true_iff. intros [[[[A B] C] Word] D].
  destruct w, r, x, b, force; cbn; try reflexivity.
  now rewrite A, B, C, Word, D.
Qed.

Ltac bool_cases :=
  repeat match goal with
  | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
  end; cbn [negb]; try reflexivity; try lia.

(* The payload byte of a VEX prefix. *)
Definition vex_payload (hi l : bool) (v pp : Z) : Z := 128 * b2z hi + 8 * (15 - v) + 4 * b2z l + pp.
Lemma vex_payload_fields hi l v pp : 0 <= v < 16 -> 0 <= pp < 4 ->
  let p := vex_payload hi l v pp in
  top p = hi /\ (p / 4 mod 2 =? 1) = l /\ p mod 4 = pp /\ 15 - p / 8 mod 16 = v.
Proof.
  intros V P. unfold vex_payload, top. destruct hi, l; cbn [b2z]; repeat split; bool_cases.
Qed.

#[local] Arguments vex_payload : simpl never.

Lemma vex_head l pp w reg vvvv rm tl : 0 <= pp < 4 -> 0 <= vvvv < 16 ->
  parse candidate (vex l pp 1 w reg vvvv rm ++ tl) =
  parse (p_vex l pp 1 w (bit3 reg) (rm_x rm) (rm_b rm) vvvv) tl.
Proof.
  intros P V. unfold vex.
  change (128 * b2z w + 8 * (15 - vvvv) + 4 * b2z l + pp) with (vex_payload w l vvvv pp).
  change (128 * b2z (negb (bit3 reg)) + 8 * (15 - vvvv) + 4 * b2z l + pp)
    with (vex_payload (negb (bit3 reg)) l vvvv pp).
  destruct (vex_payload_fields w l vvvv pp V P) as [T0 [L0 [PP0 VV0]]].
  destruct w, (bit3 reg), (rm_x rm), (rm_b rm); cbn [negb andb Z.eqb Pos.eqb app];
    unfold candidate; cbn [parse Z.eqb Pos.eqb];
    try (destruct (vex_payload_fields true l vvvv pp V P) as [T [L [PP VV]]]; rewrite T, L, PP, VV);
    try (rewrite T0, L0, PP0, VV0); reflexivity.
Qed.

(* The three payload bytes of an EVEX prefix. *)
Definition evex_p0 (r r' x b : bool) (map : Z) : Z :=
  128 * b2z (negb r) + 64 * b2z (negb x) + 32 * b2z (negb b) + 16 * b2z (negb r') + map.
Definition evex_p1 (w : bool) (v pp : Z) : Z := 128 * b2z w + 8 * (15 - v) + 4 + pp.
Definition evex_p2 (z bc v' : bool) (aaa : Z) : Z :=
  128 * b2z z + 64 + 16 * b2z bc + 8 * b2z (negb v') + aaa.

Lemma evex_p0_fields r r' x b map : 0 <= map < 16 ->
  let p := evex_p0 r r' x b map in
  negb (top p) = r /\ negb (p / 16 mod 2 =? 1) = r' /\ negb (p / 64 mod 2 =? 1) = x /\
  negb (p / 32 mod 2 =? 1) = b /\ p mod 16 = map.
Proof.
  intro M. unfold evex_p0, top. destruct r, r', x, b; cbn [b2z negb]; repeat split; bool_cases.
Qed.
Lemma evex_p1_fields w v pp : 0 <= v < 16 -> 0 <= pp < 4 ->
  let p := evex_p1 w v pp in top p = w /\ 15 - p / 8 mod 16 = v /\ p mod 4 = pp.
Proof. intros V P. unfold evex_p1, top. destruct w; cbn [b2z]; repeat split; bool_cases. Qed.
Lemma evex_p2_fields z bc v' aaa : 0 <= aaa < 8 ->
  let p := evex_p2 z bc v' aaa in
  top p = z /\ (p / 16 mod 2 =? 1) = bc /\ negb (p / 8 mod 2 =? 1) = v' /\ p mod 8 = aaa.
Proof.
  intro A. unfold evex_p2, top. destruct z, bc, v'; cbn [b2z negb]; repeat split; bool_cases.
Qed.

#[local] Arguments evex_p0 : simpl never.
#[local] Arguments evex_p1 : simpl never.
#[local] Arguments evex_p2 : simpl never.

Lemma evex_head r r' x b map w v pp z bc v' aaa tl :
  0 <= map < 16 -> 0 <= v < 16 -> 0 <= pp < 4 -> 0 <= aaa < 8 ->
  parse candidate (evex_bytes r r' x b map w v pp z bc v' aaa ++ tl) =
  parse (p_evex r r' x b map w v pp z bc v' aaa) tl.
Proof.
  intros M V P A.
  change (evex_bytes r r' x b map w v pp z bc v' aaa)
    with [0x62; evex_p0 r r' x b map; evex_p1 w v pp; evex_p2 z bc v' aaa].
  destruct (evex_p0_fields r r' x b map M) as [F1 [F2 [F3 [F4 F5]]]].
  destruct (evex_p1_fields w v pp V P) as [G1 [G2 G3]].
  destruct (evex_p2_fields z bc v' aaa A) as [H1 [H2 [H3 H4]]].
  unfold candidate. cbn [app parse Z.eqb Pos.eqb].
  now rewrite F1, F2, F3, F4, F5, G1, G2, G3, H1, H2, H3, H4.
Qed.

(* Rebuilding operands from their fields. *)
#[local] Arguments b2z : simpl never.

Lemma gpr_at_num g : gpr_at (gpr_num g) = Ret g.
Proof. destruct g; reflexivity. Qed.
Lemma nat_at_zn n : nat_at (zn n) = Ret n.
Proof.
  unfold nat_at, zn. replace (Z.of_nat n <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  now rewrite Nat2Z.id.
Qed.
Lemma zmm_join d : (d < 32)%nat ->
  nat_at (lo3 (zn d) + 8 * b2z (bit3 (zn d)) + 16 * b2z (bit4 (zn d))) = Ret d.
Proof. intro D. rewrite join5 by (unfold zn; lia). apply nat_at_zn. Qed.
Lemma xmm_join d : (d < 16)%nat -> nat_at (lo3 (zn d) + 8 * b2z (bit3 (zn d))) = Ret d.
Proof. intro D. rewrite join4 by (unfold zn; lia). apply nat_at_zn. Qed.
Lemma vvvv_join a : (a < 32)%nat -> nat_at (zn a mod 16 + 16 * b2z (bit4 (zn a))) = Ret a.
Proof.
  intro A. replace (zn a mod 16 + 16 * b2z (bit4 (zn a))) with (zn a); [apply nat_at_zn|].
  unfold bit4, b2z, zn in *. destruct (Z.eqb_spec (Z.of_nat a / 16 mod 2) 1); lia.
Qed.

#[local] Arguments rm_b : simpl never.
#[local] Arguments rm_x : simpl never.

(* Syntactic closedness: only numerals and the operators the parser uses.
   Normalizing a term that mentions a variable can be very expensive. *)
Ltac zclosed x :=
  lazymatch x with
  | Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac
  | ?a + ?b => zclosed a; zclosed b
  | ?a - ?b => zclosed a; zclosed b
  | ?a * ?b => zclosed a; zclosed b
  | ?a / ?b => zclosed a; zclosed b
  | ?a mod ?b => zclosed a; zclosed b
  | lo3 ?a => zclosed a
  | b2z ?b => bclosed b
  | alu_code ?k => is_constructor k
  | cond_code ?k => is_constructor k
  | kbin_code ?k => is_constructor k
  end
with bclosed x :=
  lazymatch x with
  | true => idtac | false => idtac
  | negb ?a => bclosed a
  | ?a && ?b => bclosed a; bclosed b
  | ?a || ?b => bclosed a; bclosed b
  | ?a =? ?b => zclosed a; zclosed b
  | ?a <=? ?b => zclosed a; zclosed b
  | ?a <? ?b => zclosed a; zclosed b
  | bit3 ?a => zclosed a
  | bit4 ?a => zclosed a
  end.

(* Evaluate branch conditions that do not mention a variable. *)
Ltac eval_ifs :=
  repeat match goal with
  | |- context [if ?c then _ else _] =>
      bclosed c;
      let v := eval vm_compute in c in
      first [constr_eq v true | constr_eq v false]; change c with v; cbv iota
  end.
Ltac simp :=
  cbv beta iota zeta;
  cbn [fst snd as_mem as_gpr as_nat bind parse wsel wbit app vsrc_of vsrc_rm vsrc_bcst imm_bytes].

Lemma rm_ok_gpr g : rm_ok (RmReg (gpr_num g)) = true.
Proof. destruct g; reflexivity. Qed.
Lemma alu_at_lo3 k : alu_at (lo3 (alu_code k)) = Ret k.
Proof. destruct k; reflexivity. Qed.
Lemma u32_bytes x : fits_unsigned 32 x = true -> x mod 256 ^ 4 = x.
Proof. exact (unsigned_word 32 x). Qed.
Lemma u64_bytes x : fits_unsigned 64 x = true -> x mod 256 ^ 8 = x.
Proof. exact (unsigned_word 64 x). Qed.

(* Opcodes that carry a register in their low three bits. *)
Lemma opreg_head w opc g imm tl :
  plain (opc + lo3 (gpr_num g)) = true ->
  parse candidate (opreg w opc g imm ++ tl) =
  parse (p_legacy w false false (bit3 (gpr_num g)) (opc + lo3 (gpr_num g))) (imm ++ tl).
Proof. intro P. unfold opreg. rewrite <- !app_assoc. cbn [app]. now apply legacy_head. Qed.
Lemma p_legacy_mov w g :
  p_legacy w false false (bit3 (gpr_num g)) (0xB8 + lo3 (gpr_num g)) =
  if w then v <- le 8 ;; Ret (MOVri64 g v) else v <- le 4 ;; Ret (MOVri32 g v).
Proof. destruct g, w; reflexivity. Qed.
Lemma p_legacy_push g :
  p_legacy false false false (bit3 (gpr_num g)) (0x50 + lo3 (gpr_num g)) = Ret (PUSH g).
Proof. destruct g; reflexivity. Qed.
Lemma p_legacy_pop g :
  p_legacy false false false (bit3 (gpr_num g)) (0x58 + lo3 (gpr_num g)) = Ret (POP g).
Proof. destruct g; reflexivity. Qed.

Ltac lits :=
  repeat match goal with
  | |- context [lo3 (Zpos ?p)] =>
      let v := eval vm_compute in (lo3 (Zpos p)) in change (lo3 (Zpos p)) with v
  | |- context [lo3 Z0] => change (lo3 Z0) with 0
  end.
Ltac closed_at :=
  repeat match goal with
  | |- context [alu_at ?x] =>
      zclosed x; let v := eval vm_compute in (alu_at x) in
      match v with Ret _ => change (alu_at x) with v end
  | |- context [cond_at ?x] =>
      zclosed x; let v := eval vm_compute in (cond_at x) in
      match v with Ret _ => change (cond_at x) with v end
  end.
Ltac rm_side := first [apply lo3_range | apply rm_ok_gpr | assumption | reflexivity | lia].
Ltac work :=
  repeat first
    [ progress simp
    | progress eval_ifs
    | progress lits
    | progress closed_at
    | rewrite gpr_join | rewrite gpr_at_num | rewrite alu_at_lo3
    | rewrite le_bind
    | rewrite p_rm_bind by rm_side ].
Ltac split_valid V :=
  cbn [valid valid_imm valid_vsrc] in V;
  repeat match type of V with (_ && _) = true => let A := fresh "V" in apply andb_true_iff in V as [V A] end;
  repeat match goal with H : gpr_eqb _ _ = true |- _ => apply gpr_eqb_eq in H; subst end.
Ltac payload :=
  change (Z.of_nat 4) with 4 in *; change (Z.of_nat 8) with 8 in *;
  rewrite ?sext8_byte, ?sext32_word, ?u32_bytes, ?u64_bytes by assumption.

Ltac legacy_rt V :=
  split_valid V; unfold encode, legacy; rewrite <- ?app_assoc; cbn [app];
  rewrite legacy_head by reflexivity; unfold p_legacy, p_two_byte; work; payload.

Definition round_trips (i : instr) : Prop :=
  forall tl, valid i = true -> parse candidate (encode i ++ tl) = Some (i, tl).

(* Legacy instructions with a ModRM byte. *)
Lemma rt_modrm i :
  match i with
  | MOVrr _ _ _ | MOVrm _ _ _ | MOVmr _ _ _ | MOVrm8 _ _ | MOVmr8 _ _ | MOVrsi _ _ | MOVmsi _ _
  | MOVZXrr8 _ _ | MOVZXrm _ _ _ | LEA _ _ | ALUrr _ _ _ _ | ALUrr8 _ _ _ | ALUrm _ _ _ _
  | ALUri _ _ _ _ _ | ALUmi _ _ _ _ _ | TESTrr _ _ _ | TESTri _ _ | INC _ _ | DEC _ _ | NOT _ _
  | ALUrm8 _ _ _ | CMPmi8 _ _ | TESTrr8 _ _ | NOT8 _ | BTSri _ _ _
  | SHIFT _ _ _ _ | SHIFTcl _ _ _ | SHL1 _ _ | SHR1 _ _ | IMUL3 _ _ _ _ _ | CMOV _ _ _ _ | SETCC _ _ => round_trips i
  | _ => True
  end.
Proof.
  destruct i; try exact I; intros tl V.
  all: try (destruct w).
  all: try (destruct op).
  all: try (destruct c).
  all: try (destruct e).
  all: try (destruct word).
  all: try (destruct to_left).
  all: try (destruct short).
  all: try solve [legacy_rt V; reflexivity].
  all: cbn [valid valid_imm] in V; rewrite ?andb_false_r in V; discriminate.
Qed.

(* Legacy instructions without one. *)
Ltac norex_rt V :=
  split_valid V; unfold encode; cbn [app];
  match goal with
  | |- parse candidate (?op :: ?rest) = _ =>
      change (op :: rest) with (rex_opt false false false false false ++ op :: rest)
  end;
  rewrite legacy_head by reflexivity; unfold p_legacy, p_two_byte; work; payload.

Lemma rt_plain i :
  match i with
  | CMPal _ | MOVri32 _ _ | MOVri64 _ _ | PUSH _ | POP _ | CALL _ | RET | JMP _ _ | JCC _ _ _ => round_trips i
  | _ => True
  end.
Proof.
  destruct i; try exact I; intros tl V.
  - split_valid V. unfold encode. rewrite opreg_head by (destruct dst; reflexivity).
    rewrite p_legacy_mov. work. payload. reflexivity.
  - split_valid V. unfold encode. rewrite opreg_head by (destruct dst; reflexivity).
    rewrite p_legacy_mov. work. payload. reflexivity.
  - reflexivity. (* CMP AL, imm8 *)
  - unfold encode. rewrite opreg_head by (destruct r; reflexivity). now rewrite p_legacy_push.
  - unfold encode. rewrite opreg_head by (destruct r; reflexivity). now rewrite p_legacy_pop.
  - norex_rt V. reflexivity.
  - reflexivity.
  - destruct short; norex_rt V; reflexivity.
  - destruct c, short; norex_rt V; reflexivity.
Qed.

(* VEX instructions. *)
Lemma rm_ok_zn n : (n < 32)%nat -> rm_ok (RmReg (zn n)) = true.
Proof. intro N. unfold rm_ok, zn. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. Qed.

Ltac nat_bounds :=
  repeat match goal with
  | H : k_ok _ = true |- _ => unfold k_ok in H; apply Nat.ltb_lt in H
  | H : zmm_ok _ = true |- _ => unfold zmm_ok in H; apply Nat.ltb_lt in H
  | H : xmm_ok _ = true |- _ => unfold xmm_ok in H; apply Nat.ltb_lt in H
  end.
Ltac closed_nat :=
  repeat match goal with
  | |- context [nat_at ?x] =>
      zclosed x; let v := eval vm_compute in (nat_at x) in
      match v with Ret _ => change (nat_at x) with v end
  end.
Ltac vside := first
  [ apply lo3_range | apply rm_ok_gpr | apply rm_ok_zn; lia | assumption | reflexivity
  | unfold zn; lia ].
Ltac vwork :=
  repeat first
    [ progress simp
    | progress eval_ifs
    | progress lits
    | progress closed_nat
    | rewrite gpr_join | rewrite gpr_at_num | rewrite nat_at_zn
    | rewrite xmm_join by lia | rewrite zmm_join by lia | rewrite vvvv_join by lia
    | rewrite le_bind
    | rewrite p_rm_bind by vside ].

Ltac vex_rt V :=
  split_valid V; nat_bounds; unfold encode, vex_op; rewrite <- ?app_assoc;
  rewrite vex_head by (unfold zn; lia); cbn [app]; unfold p_vex; vwork; payload.

Lemma rt_vex i :
  match i with
  | KMOVWrk _ _ | KMOVQkr _ _ | KMOVWkr _ _ | KORTESTW _ _ | KNOTW _ _ | KBIN _ _ _ _ | VZEROUPPER
  | VMOVDQUx _ _ | VMOVDQUx_store _ _ | VMOVDQUy _ _ | VMOVDQy_store _ _ _ | VMOVQstore _ _ | VMOVQload _ _ | VPANDNx _ _ _ =>
      round_trips i
  | _ => True
  end.
Proof.
  destruct i; try exact I; intros tl V.
  all: try (destruct op).
  all: try (destruct aligned).
  all: try solve [vex_rt V; reflexivity].
  all: reflexivity.
Qed.

(* EVEX instructions. *)
Ltac evex_rt V :=
  split_valid V; nat_bounds; unfold encode, evex_op; rewrite <- ?app_assoc;
  rewrite evex_head by (cbn [fst vbin_code vbinb_code]; unfold zn; lia); cbn [app]; unfold p_evex;
  cbn [fst snd vbin_code vbinb_code]; vwork; cbn [vbin_at]; vwork; payload.

Lemma rt_evex i :
  match i with
  | VBIN _ _ _ _ _ _ | VPBLENDMQ _ _ _ _ | VSHIFT _ _ _ _ | VSHUFI64X2 _ _ _ _
  | VINSERTI64X4 _ _ _ _ | VEXTRACTI64X4 _ _ _ | VMOVDQU8 _ _ _ _ | VMOV _ _ _ _ _ | VMOVstore _ _ _ _
  | VPBROADCASTQr _ _ | VPBROADCASTQm _ _ | VPCMPEQQ _ _ _ _ | VPCMPUQ _ _ _ _ _
  | VPTESTMQ _ _ _ | VPTESTMB _ _ _ | VPMOVQ2M _ _ | VPMOVM2B _ _ | VPABSB _ _
  | VPMOVZXWQ _ _ | VPMOVZXBQ _ _ | VBINB _ _ _ _ | VPBROADCASTBr _ _ | VPRORQ _ _ _
  | VPTERNLOGQ _ _ _ _ => round_trips i
  | _ => True
  end.
Proof.
  destruct i; try exact I; intros tl V.
  all: try (destruct op).
  all: try (destruct to_left).
  all: try (destruct aligned).
  all: repeat match goal with x : vsrc |- _ => destruct x end.
  all: try solve [evex_rt V; reflexivity].
  all: cbn [valid valid_vsrc andb] in V; repeat (rewrite ?andb_false_r in V; cbn [andb] in V);
    discriminate.
Qed.

Lemma word_store_head r x b tl :
  parse candidate (0x66 :: rex_opt false r x b false ++ 0x89 :: tl) =
  parse (p_word_store r x b 0x89) tl.
Proof. destruct r,x,b;reflexivity. Qed.

Lemma rt_word_store a src : round_trips (MOVmr16 a src).
Proof.
  intros tl V. split_valid V. unfold encode,legacy. cbn [app]. rewrite <- ?app_assoc.
  cbn [app]. rewrite word_store_head. unfold p_word_store. rewrite app_nil_r. work;payload;reflexivity.
Qed.

Lemma rt_gather dst k index d : round_trips (VPGATHERQQ dst k index d).
Proof.
  intros tl V. split_valid V. nat_bounds. unfold encode. rewrite <- ?app_assoc.
  rewrite evex_head by (unfold zn; lia). cbn [app]. unfold p_evex. simp. eval_ifs. simp.
  rewrite modrm_reg, sib_index by (auto using lo3_range; lia).
  rewrite le_bind, !zmm_join, nat_at_zn by lia. simp. payload. reflexivity.
Qed.

(* The parser recovers every valid instruction from its encoding. *)
Theorem candidate_encode i : round_trips i.
Proof.
  pose proof (rt_modrm i) as A. pose proof (rt_plain i) as B.
  pose proof (rt_vex i) as C. pose proof (rt_evex i) as D.
  destruct i; first [exact A | exact B | exact C | exact D | apply rt_word_store | apply rt_gather].
Qed.

(* Decoding inverts encoding, whatever bytes follow the instruction. *)
Theorem decode_encode i tl : valid i = true ->
  decode (encode i ++ tl) = Some (length (encode i), i).
Proof.
  intro V. unfold decode. rewrite (candidate_encode i tl V), V. cbn [andb].
  now rewrite prefix_eqb_self.
Qed.

(* Two valid instructions with the same encoding are the same instruction. *)
Corollary encode_injective i j : valid i = true -> valid j = true -> encode i = encode j -> i = j.
Proof.
  intros Vi Vj E. pose proof (decode_encode i [] Vi) as Di. pose proof (decode_encode j [] Vj) as Dj.
  rewrite E in Di. rewrite Di in Dj. now injection Dj.
Qed.

(* No valid encoding is a proper prefix of another: the decoder's answer
   on a byte string determines how many bytes the instruction occupies. *)
Corollary decode_complete bs n i : decode bs = Some (n, i) ->
  forall tl, decode (firstn n bs ++ tl) = Some (n, i).
Proof.
  intros D tl. destruct (decode_sound _ _ _ D) as [V [-> E]]. rewrite E. now apply decode_encode.
Qed.

Lemma length_le_bytes n : forall x, length (le_bytes n x) = n.
Proof. induction n as [|n IH]; intro x; [reflexivity|]. unfold le_bytes; fold le_bytes. cbn [length]. now rewrite IH. Qed.

(* Every valid instruction is nonempty and fits the fifteen-byte fetch window. *)
Theorem encode_length i : valid i = true -> (0 < length (encode i) <= 15)%nat.
Proof.
  intros _. destruct i; unfold encode;
  repeat match goal with
  | a : addr |- _ => destruct a as [? [[? ?]|] [|?|?]|?]
  | b : vsrc |- _ => destruct b as [?|[? [[? ?]|] [|?|?]|?]|[? [[? ?]|] [|?|?]|?]]
  | e : immenc |- _ => destruct e
  | w : width |- _ => destruct w
  | x : bool |- _ => destruct x
  end;
  unfold opreg, legacy, vex_op, evex_op;
  unfold rex_opt, vex, evex_bytes, enc_rm, vsrc_rm, disp_bytes, imm_bytes;
  cbn [le_bytes app length];
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  repeat progress (rewrite ?length_app, ?length_le_bytes; cbn [length app]); lia.
Qed.

(* Legacy clients can ask for a bounded fetch from a verified decode. *)
Lemma decode_windowed bs n i : decode bs=Some(n,i) ->
  decode (firstn 15 bs)=Some(n,i).
Proof.
 intro D. destruct (decode_sound _ _ _ D) as [V [Size _]].
 pose proof (proj2 (encode_length _ V)) as Short.
 rewrite <- (firstn_skipn n (firstn 15 bs)) at 1.
 rewrite firstn_firstn,Nat.min_l by lia. apply decode_complete,D.
Qed.
