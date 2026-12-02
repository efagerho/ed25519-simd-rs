From Machine.core Require Bits.
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require State Instr Encode Step.
From Machine.core.theory Require Basics.
Import ListNotations.
Open Scope Z_scope.

(* A vector-kernel instruction is a core instruction: an unmasked EVEX.512
   form that writes a ZMM destination. Register numbers name architectural
   registers. Load takes a GPR base and byte displacement. *)
Definition instruction := Instr.instr.

Definition gpr_nat (n : nat) : State.gpr :=
  match State.gpr_of_num (Z.of_nat n) with Some g => g | None => State.RAX end.
Lemma gpr_nat_num g : gpr_nat (Z.to_nat (State.gpr_num g)) = g.
Proof. now destruct g. Qed.
Definition vector_at (base : nat) (disp : Z) : Instr.vsrc :=
  let g := gpr_nat base in Instr.VMem (Instr.Mem g None (Encode.disp_for 64 g disp)).
Definition madd (high : bool) : Instr.vbin :=
  if high then Instr.VPMADD52HUQ else Instr.VPMADD52LUQ.

Definition Copy (dst src : nat) : instruction := Instr.VMOV true dst 0 false (Instr.VReg src).
Definition Load (dst base : nat) (disp : Z) : instruction :=
  Instr.VMOV false dst 0 false (vector_at base disp).
Definition Xor (dst a b : nat) : instruction := Instr.VBIN Instr.VPXORQ dst 0 false a (Instr.VReg b).
Definition Add (dst a b : nat) : instruction := Instr.VBIN Instr.VPADDQ dst 0 false a (Instr.VReg b).
Definition Sub (dst a b : nat) : instruction := Instr.VBIN Instr.VPSUBQ dst 0 false a (Instr.VReg b).
Definition Mul (dst a b : nat) : instruction := Instr.VBIN Instr.VPMULLQ dst 0 false a (Instr.VReg b).
Definition Shl (dst a n : nat) : instruction := Instr.VSHIFT true dst a (Z.of_nat n).
Definition Shr (dst a n : nat) : instruction := Instr.VSHIFT false dst a (Z.of_nat n).
Definition And (dst a b : nat) : instruction := Instr.VBIN Instr.VPANDQ dst 0 false a (Instr.VReg b).
Definition Madd (dst : nat) (high : bool) (a b : nat) : instruction :=
  Instr.VBIN (madd high) dst 0 false a (Instr.VReg b).
Definition MaddMem (dst : nat) (high : bool) (a base : nat) (disp : Z) : instruction :=
  Instr.VBIN (madd high) dst 0 false a (vector_at base disp).

(* The register an instruction writes and the cell [base + disp] it loads. *)
Definition destination (i : instruction) : nat :=
  match i with
  | Instr.VMOV _ d _ _ _ | Instr.VBIN _ d _ _ _ _ | Instr.VSHIFT _ d _ _ => d
  | _ => 0%nat
  end.
Definition reads (i : instruction) : list (nat * Z) :=
  match i with
  | Instr.VMOV _ _ _ _ (Instr.VMem (Instr.Mem g None d))
  | Instr.VBIN _ _ _ _ _ (Instr.VMem (Instr.Mem g None d)) =>
      [(Z.to_nat (State.gpr_num g), Step.disp_value 64 d)]
  | _ => []
  end.
Definition load_operands (code : list instruction) := flat_map reads code.

(* The supported forms, with operands the core encodes. *)
Definition encodable (i : instruction) : bool :=
  match i with
  | Instr.VMOV true _ O false (Instr.VReg _)
  | Instr.VMOV false _ O false (Instr.VMem (Instr.Mem _ None _))
  | Instr.VSHIFT _ _ _ _ => Instr.valid i
  | Instr.VBIN op _ O false _ (Instr.VReg _) =>
      match op with
      | Instr.VPXORQ | Instr.VPADDQ | Instr.VPSUBQ | Instr.VPMULLQ | Instr.VPANDQ
      | Instr.VPMADD52LUQ | Instr.VPMADD52HUQ => Instr.valid i
      | _ => false
      end
  | Instr.VBIN (Instr.VPMADD52LUQ | Instr.VPMADD52HUQ) _ O false _ (Instr.VMem (Instr.Mem _ None _)) =>
      Instr.valid i
  | _ => false
  end.

(* At a fixed qword lane, read [base + disp] through the supplied memory view. *)
Definition operand_bits (load : nat -> Z -> Z) (r : nat -> Z) (b : Instr.vsrc) :=
  match b with
  | Instr.VReg z => r z
  | Instr.VMem (Instr.Mem g None d) => load (Z.to_nat (State.gpr_num g)) (Step.disp_value 64 d)
  | _ => 0
  end.
(* The lane the destination receives, computed with the step function's lane
   operations. A shift count is read as a natural number, which keeps every
   result a 64-bit word. Outside the supported forms the registers are kept. *)
Definition bits (load : nat -> Z -> Z) (r : nat -> Z) (i : instruction) :=
  match i with
  | Instr.VMOV _ _ _ _ b => operand_bits load r b
  | Instr.VBIN op d _ _ a b =>
      Step.vbin_lane op (fun _ => r d) (fun _ => r a) (fun _ => operand_bits load r b) 0
  | Instr.VSHIFT to_left _ a n => (if to_left then Bits.vpsllq else Bits.vpsrlq) (r a) (Z.to_nat n)
  | _ => r 0%nat
  end.

(* A point update of a register file or a symbolic wire environment. *)
Definition put {A} (s:nat->A) i x j := if Nat.eqb i j then x else s j.
Fixpoint run (load : nat -> Z -> Z) (code : list instruction) (r : nat -> Z) :=
  match code with
  | [] => r
  | i :: rest => run load rest (put r (destination i) (bits load r i))
  end.

(* Only the cell an instruction reads matters to its result. *)
Lemma bits_reads load1 load2 r1 r2 i :
 (forall b d, In (b,d) (reads i) -> load1 b d = load2 b d) -> (forall r, r1 r = r2 r) ->
 bits load1 r1 i = bits load2 r2 i.
Proof.
 intros L R.
 assert (S : forall b, match i with Instr.VMOV _ _ _ _ c | Instr.VBIN _ _ _ _ _ c => c = b | _ => False end ->
   operand_bits load1 r1 b = operand_bits load2 r2 b).
 { intros [a|[g [ix|] d|rel]|a] Use; cbn [operand_bits]; auto.
   apply L. destruct i; try contradiction; subst; now left. }
 destruct i; cbn [bits]; rewrite ?R, ?S by reflexivity; reflexivity.
Qed.
Lemma bits_ext load1 load2 r1 r2 i :
 (forall b d, load1 b d = load2 b d) -> (forall r, r1 r = r2 r) ->
 bits load1 r1 i = bits load2 r2 i.
Proof. intros L R. apply bits_reads; auto. Qed.
Lemma run_ext load1 load2 code r1 r2 :
 (forall b d, load1 b d = load2 b d) -> (forall r, r1 r = r2 r) ->
 forall r, run load1 code r1 r = run load2 code r2 r.
Proof.
 intro L; revert r1 r2; induction code as [|i tail IH];
 intros r1 r2 R; [exact R|].
 cbn [run]; apply IH; intro r; unfold put; destruct (Nat.eqb _ r); [|apply R].
 now apply bits_ext.
Qed.
Lemma run_app load a b r : run load (a++b) r = run load b (run load a r).
Proof. revert r; induction a as [|i a IH]; intro r; cbn [run app]; auto. Qed.

Lemma bits_madd load r high d k zero a b :
 bits load r (Instr.VBIN (madd high) d k zero a b) =
 Bits.madd52 high (r d) (r a) (operand_bits load r b).
Proof. now destruct high. Qed.

(* A memory form reads the base register and displacement it names. *)
Lemma num_gpr_nat b : (b < 16)%nat -> Z.to_nat (State.gpr_num (gpr_nat b)) = b.
Proof. intro B. do 16 (destruct b as [|b]; [reflexivity|]). lia. Qed.
Lemma bits_Load load r d base disp : (base < 16)%nat ->
 bits load r (Load d base disp) = load base disp.
Proof.
 intro B. unfold Load, vector_at. cbn [bits operand_bits].
 now rewrite num_gpr_nat, Basics.disp_value_for by (exact B || lia).
Qed.
Lemma bits_MaddMem load r d high a base disp : (base < 16)%nat ->
 bits load r (MaddMem d high a base disp) = Bits.madd52 high (r d) (r a) (load base disp).
Proof.
 intro B. unfold MaddMem, vector_at. rewrite bits_madd. cbn [operand_bits].
 now rewrite num_gpr_nat, Basics.disp_value_for by (exact B || lia).
Qed.

(* The instructions [encodable] admits, one case per constructor and in that
   order. A memory source keeps its core address: an operand has several
   displacement encodings. *)
Inductive kernel_shape : instruction -> Prop :=
| CopyShape d a : kernel_shape (Instr.VMOV true d 0 false (Instr.VReg a))
| LoadShape d g disp : kernel_shape (Instr.VMOV false d 0 false (Instr.VMem (Instr.Mem g None disp)))
| XorShape d a b : kernel_shape (Instr.VBIN Instr.VPXORQ d 0 false a (Instr.VReg b))
| AddShape d a b : kernel_shape (Instr.VBIN Instr.VPADDQ d 0 false a (Instr.VReg b))
| SubShape d a b : kernel_shape (Instr.VBIN Instr.VPSUBQ d 0 false a (Instr.VReg b))
| MulShape d a b : kernel_shape (Instr.VBIN Instr.VPMULLQ d 0 false a (Instr.VReg b))
| ShlShape d a n : kernel_shape (Instr.VSHIFT true d a (Z.of_nat n))
| ShrShape d a n : kernel_shape (Instr.VSHIFT false d a (Z.of_nat n))
| AndShape d a b : kernel_shape (Instr.VBIN Instr.VPANDQ d 0 false a (Instr.VReg b))
| MaddShape d high a b : kernel_shape (Instr.VBIN (madd high) d 0 false a (Instr.VReg b))
| MaddMemShape d high a g disp :
    kernel_shape (Instr.VBIN (madd high) d 0 false a (Instr.VMem (Instr.Mem g None disp))).
Lemma encodable_shape i : encodable i = true -> kernel_shape i.
Proof.
 destruct i; try discriminate.
 - destruct op, k as [|k], zero, b as [z|[g [ix|] disp|rel]|m]; try discriminate; intros _;
   first [constructor | exact (MaddShape _ true _ _) | exact (MaddShape _ false _ _)
         | exact (MaddMemShape _ true _ _ _) | exact (MaddMemShape _ false _ _ _)].
 - cbn [encodable Instr.valid]. intro V. apply andb_true_iff in V as [_ V].
   apply andb_true_iff in V as [V _]. apply Z.leb_le in V.
   rewrite <- (Z2Nat.id count V). destruct to_left; constructor.
 - destruct aligned, k as [|k], zero, src as [z|[g [ix|] disp|rel]|m]; try discriminate; intros _; constructor.
Qed.
