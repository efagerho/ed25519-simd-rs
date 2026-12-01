From Coq Require Import ZArith List Bool Lia.
From Machine Require sym.assembly.ProgramLayout.
From Machine.core Require State Instr Encode Step.
From Machine.core.theory Require Basics.
Import ListNotations. Local Open Scope Z_scope.

(* The two memory addressing forms used here. An optional RAX index uses
   scale one. [LeaTwice] separately identifies the LEA with scale two. *)
Record address := Addr { base : nat; indexed : bool; displacement : Z }.

Definition disp8 n := (-128 <=? n) && (n <? 128).
(* Each form below is one core instruction; its bytes are the core encoder's.
   [tuple] is the EVEX compressed-displacement scale of the operand. *)
Definition core_addr tuple a :=
  let b := ProgramLayout.gpr_nat (base a) in
  Instr.Mem b (if indexed a then Some (State.RAX, Instr.S1) else None)
            (Encode.disp_for tuple b (displacement a)).
Definition imm_form (dst : nat) (n : Z) : Instr.immenc :=
  if disp8 n then Instr.Imm8 else if (dst =? 0)%nat then Instr.ImmAcc else Instr.Imm32.
Local Notation g := ProgramLayout.gpr_nat.
Definition LeaTwice (dst index : nat) :=
  Instr.LEA (g dst) (Instr.Mem (g dst) (Some (g index, Instr.S2)) Instr.NoDisp).
Definition LoadG (dst : nat) (src : address) := Instr.MOVrm Instr.W64 (g dst) (core_addr 1 src).
Definition UnpackWords (high : bool) (d a b : nat) :=
  Instr.VBIN (if high then Instr.VPUNPCKHQDQ else Instr.VPUNPCKLQDQ) d 0 false a (Instr.VReg b).
Definition ShuffleWords (d a b imm : nat) := Instr.VSHUFI64X2 d a b (Z.of_nat imm).
Definition MovZX (two_bytes : bool) (src : address) := Instr.MOVZXrm two_bytes State.RAX (core_addr 1 src).
Definition CopyEaxToR11d := Instr.MOVrr Instr.W32 State.R11 State.RAX.
Definition ShrR11d (count : nat) := Instr.SHIFT false Instr.W32 State.R11 (Z.of_nat count).
Definition And32 (dst : nat) (imm : Z) := Instr.ALUri Instr.And Instr.W32 (g dst) imm (imm_form dst imm).
Definition XorEax (imm : Z) := Instr.ALUri Instr.Xor Instr.W32 State.RAX imm (imm_form 0 imm).
Definition OrEaxR11d := Instr.ALUrr Instr.Or Instr.W32 State.RAX State.R11.
Definition ImulEax (imm : Z) := Instr.IMUL3 Instr.W32 State.RAX State.RAX imm (disp8 imm).
Definition AddRax (src : address) := Instr.ALUrm Instr.Add Instr.W64 State.RAX (core_addr 1 src).
Definition LoadY (dst : nat) (src : address) := Instr.VMOVDQUy dst (core_addr 1 src).
Definition LoadZ (dst : nat) (src : address) := Instr.VMOV false dst 0 false (Instr.VMem (core_addr 64 src)).
Definition InsertY (dst src_reg : nat) (src : address) (upper : bool) :=
  Instr.VINSERTI64X4 dst src_reg (core_addr 32 src) (if upper then 1 else 0).
Notation encode := Encode.encode (only parsing).

(* The address form a core operand stands for. Every index reads as RAX
   with scale one; [valid] accepts no other. *)
Definition gpr_index (r : State.gpr) : nat := Z.to_nat (State.gpr_num r).
Definition of_core tuple (a : Instr.addr) := match a with
  | Instr.Mem b index d =>
      Addr (gpr_index b) (match index with Some _ => true | None => false end) (Step.disp_value tuple d)
  | Instr.RipRel d => Addr 0 false d end.

Definition addr_ok a := (base a <? 16)%nat && (-2^31 <=? displacement a) && (displacement a <? 2^31).
Lemma addr_base a : addr_ok a = true -> (base a < 16)%nat.
Proof. unfold addr_ok. rewrite !andb_true_iff, Nat.ltb_lt. tauto. Qed.
Definition disp_eqb (x y : Instr.disp) := match x, y with
  | Instr.NoDisp, Instr.NoDisp => true
  | Instr.Disp8 a, Instr.Disp8 b | Instr.Disp32 a, Instr.Disp32 b => a =? b
  | _, _ => false end.
Definition immenc_eqb (x y : Instr.immenc) := match x, y with
  | Instr.Imm8, Instr.Imm8 | Instr.Imm32, Instr.Imm32 | Instr.ImmAcc, Instr.ImmAcc => true
  | _, _ => false end.
Lemma immenc_eqb_eq x y : immenc_eqb x y = true -> x = y.
Proof. destruct x, y; (discriminate || reflexivity). Qed.
(* [core_addr] builds exactly the operands this accepts. *)
Definition operand_ok tuple (a : Instr.addr) := match a with
  | Instr.Mem b index d =>
      match index with
      | None => true | Some (i, Instr.S1) => State.gpr_eqb i State.RAX | Some _ => false end &&
      disp_eqb d (Encode.disp_for tuple b (Step.disp_value tuple d)) && addr_ok (of_core tuple a)
  | Instr.RipRel _ => false end.
(* An instruction is valid when one of the forms above builds it from
   arguments in range. *)
Definition valid (ins : Instr.instr) :=
  let n := gpr_index in let rax r := State.gpr_eqb r State.RAX in let r11 r := State.gpr_eqb r State.R11 in
  let low := fun r => (r <? 32)%nat in let small imm := (0 <=? imm) && (imm <? 2^31) in
  match ins with
  | Instr.LEA d (Instr.Mem b (Some (i, Instr.S2)) Instr.NoDisp) =>
      State.gpr_eqb b d && negb (Nat.eqb (n d mod 8) 5) && negb (Nat.eqb (n i) 4)
  | Instr.MOVrm Instr.W64 _ a => operand_ok 1 a
  | Instr.VBIN (Instr.VPUNPCKLQDQ | Instr.VPUNPCKHQDQ) d O false a (Instr.VReg b) => forallb low [d;a;b]
  | Instr.VSHUFI64X2 d a b i => forallb low [d;a;b] && (0 <=? i) && (i <? 256)
  | Instr.MOVZXrm _ d a | Instr.ALUrm Instr.Add Instr.W64 d a => rax d && operand_ok 1 a
  | Instr.MOVrr Instr.W32 d s => r11 d && rax s
  | Instr.SHIFT false Instr.W32 r count => r11 r && (0 <? count) && (count <? 32)
  | Instr.ALUri Instr.And Instr.W32 d imm e => small imm && immenc_eqb e (imm_form (n d) imm)
  | Instr.ALUri Instr.Xor Instr.W32 d imm e => rax d && small imm && immenc_eqb e (imm_form 0 imm)
  | Instr.ALUrr Instr.Or Instr.W32 d s => rax d && r11 s
  | Instr.IMUL3 Instr.W32 d s imm short => rax d && rax s && small imm && Bool.eqb short (disp8 imm)
  | Instr.VMOVDQUy d a => (d <? 16)%nat && (base (of_core 1 a) <? 8)%nat && operand_ok 1 a
  | Instr.VMOV false d O false (Instr.VMem a) => low d && operand_ok 64 a
  | Instr.VINSERTI64X4 d r a imm => low d && low r && operand_ok 32 a && ((imm =? 0) || (imm =? 1))
  | _ => false end.

Lemma gpr_nat_index r : g (gpr_index r) = r.
Proof. destruct r; reflexivity. Qed.
Lemma index_range r : (gpr_index r <? 16)%nat = true.
Proof. destruct r; reflexivity. Qed.
Lemma index_gpr_nat b : (b < 16)%nat -> gpr_index (g b) = b.
Proof. intro B. do 16 (destruct b as [|b]; [reflexivity|]). lia. Qed.
Lemma of_core_addr tuple a : 0 < tuple -> (base a < 16)%nat -> of_core tuple (core_addr tuple a) = a.
Proof.
  intros T B. destruct a as [b ix d]. unfold core_addr, of_core. cbn [base indexed displacement] in *.
  rewrite index_gpr_nat, Basics.disp_value_for by assumption. now destruct ix.
Qed.
Lemma operand_ok_addr tuple a : operand_ok tuple a = true ->
  a = core_addr tuple (of_core tuple a) /\ addr_ok (of_core tuple a) = true.
Proof.
  destruct a as [b ix d|d]; [|discriminate]. unfold operand_ok. rewrite !andb_true_iff. intros [[Ix D] Ok].
  split; [|exact Ok]. unfold core_addr, of_core. cbn [base indexed displacement]. rewrite gpr_nat_index.
  replace (Encode.disp_for tuple b (Step.disp_value tuple d)) with d
    by (destruct d, (Encode.disp_for tuple b _); try discriminate D; try reflexivity;
        apply Z.eqb_eq in D; now subst).
  destruct ix as [[i []]|]; try discriminate Ix; [|reflexivity].
  apply Basics.gpr_eqb_eq in Ix. now subst.
Qed.

(* The arguments [valid] accepts for each form. *)
Inductive shape : Instr.instr -> Prop :=
| IsLeaTwice d i : (d <? 16)%nat && (i <? 16)%nat && negb (Nat.eqb (d mod 8) 5) && negb (Nat.eqb i 4) = true ->
    shape (LeaTwice d i)
| IsLoadG d a : (d <? 16)%nat && addr_ok a = true -> shape (LoadG d a)
| IsUnpackWords h d a b : forallb (fun r=>(r <?32)%nat) [d;a;b] = true -> shape (UnpackWords h d a b)
| IsShuffleWords d a b i : forallb (fun r=>(r <?32)%nat) [d;a;b] && (i <? 256)%nat = true ->
    shape (ShuffleWords d a b i)
| IsMovZX two a : addr_ok a = true -> shape (MovZX two a)
| IsCopyEaxToR11d : shape CopyEaxToR11d
| IsShrR11d n : (0 <? n)%nat && (n <? 32)%nat = true -> shape (ShrR11d n)
| IsAnd32 d n : (d <? 16)%nat && (0 <=? n) && (n <? 2^31) = true -> shape (And32 d n)
| IsXorEax n : (0 <=? n) && (n <? 2^31) = true -> shape (XorEax n)
| IsOrEaxR11d : shape OrEaxR11d
| IsImulEax n : (0 <=? n) && (n <? 2^31) = true -> shape (ImulEax n)
| IsAddRax a : addr_ok a = true -> shape (AddRax a)
| IsLoadY d a : (d <? 16)%nat && (base a <? 8)%nat && addr_ok a = true -> shape (LoadY d a)
| IsLoadZ d a : (d <? 32)%nat && addr_ok a = true -> shape (LoadZ d a)
| IsInsertY d r a hi : (d <? 32)%nat && (r <? 32)%nat && addr_ok a = true -> shape (InsertY d r a hi).

Local Ltac conj := first [assumption | reflexivity | apply andb_true_iff; split; conj].
Lemma valid_shape i : valid i = true -> shape i.
Proof.
  intro V. destruct i; cbn [valid] in V; try discriminate V.
  all: repeat match type of V with context [match ?x with _ => _ end] =>
    is_var x; destruct x; try discriminate V end.
  all: repeat rewrite andb_true_iff in V.
  all: repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : State.gpr_eqb _ _ = true |- _ => apply Basics.gpr_eqb_eq in H; subst
    | H : operand_ok _ _ = true |- _ => let E := fresh in apply operand_ok_addr in H as [E H]; rewrite E; clear E
    | H : Bool.eqb _ _ = true |- _ => apply eqb_prop in H; subst
    | H : (0 <? _) = true |- _ => apply Z.ltb_lt in H
    | H : (0 <=? ?c) = true, L : (?c <? 256) = true |- _ => apply Z.leb_le in H
    | H : (_ =? 0) || (_ =? 1) = true |- _ => apply orb_true_iff in H as [H|H]; apply Z.eqb_eq in H; subst
    end.
  all: repeat match goal with
    | |- context [Instr.LEA ?d] => is_var d; rewrite <-(gpr_nat_index d)
    | |- context [Instr.MOVrm _ ?d] => is_var d; rewrite <-(gpr_nat_index d)
    | |- context [Instr.ALUri _ _ ?d] => is_var d; rewrite <-(gpr_nat_index d)
    | |- context [Some (?i, _)] => is_var i; rewrite <-(gpr_nat_index i)
    | |- context [Instr.SHIFT _ _ _ ?c] => is_var c; rewrite <-(Z2Nat.id c) by lia
    | |- context [Instr.VSHUFI64X2 _ _ _ ?c] => is_var c; rewrite <-(Z2Nat.id c) by lia
    | H : immenc_eqb _ _ = true |- _ => apply immenc_eqb_eq in H; subst
    end.
  - exact IsCopyEaxToR11d.
  - apply IsLoadG. rewrite index_range. conj.
  - apply IsMovZX. conj.
  - apply IsLeaTwice. rewrite !index_range. conj.
  - exact IsOrEaxR11d.
  - apply IsAddRax. conj.
  - apply IsAnd32. rewrite index_range. conj.
  - apply IsXorEax. conj.
  - apply IsShrR11d. apply andb_true_iff; split; apply Nat.ltb_lt; lia.
  - apply IsImulEax. conj.
  - exact (IsUnpackWords false _ _ _ V).
  - exact (IsUnpackWords true _ _ _ V).
  - apply IsShuffleWords. apply andb_true_iff; split; [assumption|apply Nat.ltb_lt; lia].
  - apply (IsInsertY _ _ _ false). conj.
  - apply (IsInsertY _ _ _ true). conj.
  - apply IsLoadZ. conj.
  - apply IsLoadY. conj.
Qed.

(* Conversely, [valid] accepts each form on those arguments. *)
Lemma core_addr_ok tuple a : 0 < tuple -> addr_ok a = true -> operand_ok tuple (core_addr tuple a) = true.
Proof.
  intros T Ok. pose proof (of_core_addr tuple a T (addr_base _ Ok)) as E.
  unfold operand_ok. unfold core_addr at 1. rewrite E, Ok. cbv zeta. rewrite Basics.disp_value_for by exact T.
  destruct (Encode.disp_for _ _ _), (indexed a); cbn [disp_eqb andb]; now rewrite ?Z.eqb_refl.
Qed.
Lemma shape_valid i : shape i -> valid i = true.
Proof.
  destruct 1 as [d i Ok|d a Ok|h d a b Ok|d a b i Ok|two a Ok| |n Ok|d n Ok|n Ok| |n Ok|a Ok|d a Ok|d a Ok|d r a hi Ok];
    repeat rewrite andb_true_iff in Ok.
  - destruct Ok as [[[D I] A] B]. apply Nat.ltb_lt in D, I. unfold LeaTwice. cbn [valid].
    rewrite !index_gpr_nat by assumption. now rewrite A, B, (proj2 (Basics.gpr_eqb_eq _ _) eq_refl).
  - apply core_addr_ok; [lia|tauto].
  - destruct h; exact Ok.
  - destruct Ok as [R I]. apply Nat.ltb_lt in I. unfold ShuffleWords. cbn [valid]. rewrite R.
    apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
  - apply core_addr_ok; [lia|exact Ok].
  - reflexivity.
  - destruct Ok as [A B]. apply Nat.ltb_lt in A, B. apply andb_true_iff; split; apply Z.ltb_lt; lia.
  - destruct Ok as [[D A] B]. apply Nat.ltb_lt in D. unfold And32. cbn [valid].
    rewrite index_gpr_nat, A, B by assumption. now destruct (imm_form d n).
  - destruct Ok as [A B]. unfold XorEax. cbn [valid]. rewrite A, B. now destruct (imm_form 0 n).
  - reflexivity.
  - destruct Ok as [A B]. unfold ImulEax. cbn [valid]. rewrite A, B. now destruct (disp8 n).
  - apply core_addr_ok; [lia|exact Ok].
  - destruct Ok as [[D B] A]. unfold LoadY. cbn [valid].
    now rewrite of_core_addr, D, B, core_addr_ok by (lia || auto using addr_base).
  - destruct Ok as [D A]. unfold LoadZ. cbn [valid]. now rewrite D, core_addr_ok by (lia || exact A).
  - destruct Ok as [[D R] A]. unfold InsertY. cbn [valid]. rewrite D, R, core_addr_ok by (lia || exact A).
    now destruct hi.
Qed.
