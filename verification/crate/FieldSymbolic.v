From Machine.core Require Bits.
From ProofArithmetic Require Import Interval.
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require State Instr Step.
From Machine Require Import sym.assembly.Instructions.
From Curve25519 Require Import Radix51.
From Curve25519 Require Import FieldPolynomial.
From ProofArithmetic.x86 Require KernelExpressions.
Import ListNotations.
Open Scope Z_scope.

Definition rhs := KernelExpressions.rhs 51.
Definition madd_expr := WordExpressions.madd_expr.
Definition legal_rhs (i:instruction) := match rhs i with
 | Some e => legal e
 | None => match i with Instr.VMOV _ _ _ _ (Instr.VMem _) | Instr.VBIN _ _ _ _ _ (Instr.VMem _) => true | _ => false end end.
Definition supported (i:instruction) := match i with
 | Instr.VBIN Instr.VPXORQ _ _ _ a (Instr.VReg b) => Nat.eqb a b | Instr.VBIN Instr.VPANDQ _ _ _ _ (Instr.VReg b) => Nat.eqb b 29
 | _ => true end.
Definition madd_inputs {A} (acc lhs rhs:A) i :=
 if Nat.eqb i 0 then acc else if Nat.eqb i 1 then lhs else rhs.
Definition high_half op := match op with Instr.VPMADD52HUQ => true | _ => false end.
Definition aexec (loads:nat -> Z -> interval) s (i:instruction) := match i, reads i with
 | Instr.VBIN op dst _ _ a _, [(b,d)] =>
   abstract (madd_inputs (s dst) (s a) (loads b d)) (madd_expr (high_half op) (V 0) (V 1) (V 2))
 | Instr.VMOV _ _ _ _ _, [(b,d)] => loads b d
 | _, _ => match rhs i with Some e => abstract s e | None => s (destination i) end end.
Fixpoint arun hints loads code s := match code with
 | [] => s
 | i::tail => arun hints loads tail (put s (destination i) (refine hints (aexec loads s i))) end.
Definition legal_instruction (i:instruction) :=
 encodable i && negb (Nat.eqb (destination i) 29) && supported i && legal_rhs i.

Lemma rhs_ok load r i e : r 29%nat=radix-1 -> supported i=true ->
 rhs i=Some e -> bits load r i=val r e.
Proof.
 intros Mask Form;apply KernelExpressions.rhs_ok;[lia|].
 destruct i;try exact Logic.I;destruct op,b;try exact Logic.I;
 cbn [supported KernelExpressions.operand_ok] in *;apply Nat.eqb_eq in Form;
 [exact Form|subst;rewrite Mask;reflexivity].
Qed.

Lemma madd_value high acc lhs rhs0 :
 Bits.madd52 high acc lhs rhs0 = val (madd_inputs acc lhs rhs0) (madd_expr high (V 0) (V 1) (V 2)).
Proof.
 unfold Bits.madd52, Bits.w64;cbn [madd_expr WordExpressions.madd_expr val madd_inputs Nat.eqb].
 repeat rewrite Z.land_ones by lia;destruct high;
 try rewrite Z.shiftr_div_pow2 by lia;reflexivity.
Qed.

Definition loads_of (code:list instruction) := load_operands code.
Theorem run_ok env hints loads load code s r :
 Forall (valid_hint env) hints ->
 (forall b d, In (b,d) (loads_of code) -> models env (loads b d) (load b d)) ->
 r 29%nat=radix-1 -> (forall i, models env (s i) (r i)) ->
 forallb legal_instruction code=true ->
 forall j, models env (arun hints loads code s j) (run load code r j).
Proof.
 intro Hints; revert s r; induction code as [|i tail IH]; intros s r Mem Mask R Check;
 cbn [arun run]; [exact R|].
 apply andb_true_iff in Check as [Head Tail]. unfold legal_instruction in Head.
 repeat rewrite andb_true_iff in Head. destruct Head as [[[Encode Dest] Form] Legal].
 apply negb_true_iff in Dest. apply IH; auto.
 - intros b disp Member. apply Mem. unfold loads_of in *; cbn [load_operands flat_map].
   apply in_or_app; now right.
 - unfold put; rewrite Dest; exact Mask.
 - intro j; unfold put; destruct (Nat.eqb _ j); [|apply R].
   apply refine_ok; [exact Hints|].
   assert (Here : forall b d, reads i=[(b,d)] -> models env (loads b d) (load b d))
     by (intros b d E; apply Mem; unfold loads_of; cbn [load_operands flat_map]; rewrite E; now left).
   destruct (encodable_shape i Encode) as [d a|d g disp|d a b|d a b|d a b|d a b|d a n|d a n|d a b|d high a b|d high a g disp];
   cbn [aexec reads rhs KernelExpressions.rhs legal_rhs destination] in *;
   try (erewrite rhs_ok by (eassumption || reflexivity); apply abstract_ok; assumption).
   + exact (Here _ _ eq_refl).
   + destruct high; (erewrite rhs_ok by (eassumption || reflexivity); apply abstract_ok; assumption).
   + rewrite bits_madd; cbn [operand_bits].
     replace (high_half (madd high)) with high by now destruct high.
     rewrite madd_value. apply (abstract_ok env _ (madd_inputs (r d) (r a) (load _ _))).
     * intro i;unfold madd_inputs;destruct (Nat.eqb i 0),(Nat.eqb i 1);auto;exact (Here _ _ eq_refl).
     * destruct high;reflexivity.
Qed.
