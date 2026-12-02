From ProofArithmetic Require Import Interval Polynomial.
From Coq Require Import List ZArith Bool Lia Ring.
From Machine Require Import sym.assembly.Instructions.
From Machine.core Require State Instr.
From Ed25519Simd.Scalar Require Import ScalarSpec.
From ProofArithmetic.x86 Require KernelExpressions.
Import ListNotations. Open Scope Z_scope.

(* This checker reuses the existing proved interval and polynomial engines.
   Masks are checked at each instruction; no special mask register is trusted. *)
Definition rhs := KernelExpressions.rhs 52.
Definition step loads s (i:instruction) := match i,reads i with
 | Instr.VMOV _ _ _ _ _,[(b,d)]=>loads b d
 | _,_=>match rhs i with Some e=>abstract s e | None=>s (destination i) end end.
Definition legal_rhs (i:instruction) := match i,reads i with
 | Instr.VMOV _ _ _ _ _,[_]=>true
 | _,_=>match rhs i with Some e=>legal e | None=>false end end.
Definition singleton a n := (lower a=?n)&&(upper a=?n).
Definition supported s (i:instruction) := match i with
 | Instr.VBIN Instr.VPXORQ _ _ _ a (Instr.VReg b)=>Nat.eqb a b
 | Instr.VBIN Instr.VPANDQ _ _ _ _ (Instr.VReg b)=>singleton(s b)(B-1)
 | Instr.VBIN _ _ _ _ _ (Instr.VMem _)=>false | _=>true end.
Definition legal_step s (i:instruction) := encodable i && supported s i && legal_rhs i.
Fixpoint arun loads code s := match code with []=>s | i::tail=>
 arun loads tail(put s (destination i)(step loads s i)) end.
Fixpoint check loads code s := match code with []=>true | i::tail=>
 legal_step s i && check loads tail(put s (destination i)(step loads s i)) end.
Definition loads_of (code:list instruction) := flat_map(fun i=>match i with
 | Instr.VMOV _ _ _ _ _=>reads i | _=>[] end)code.
Lemma singleton_sound env (s:nat->interval) (r:nat->Z) b n : (forall i,models env(s i)(r i)) ->
 singleton(s b)n=true ->r b=n.
Proof. intros H E;unfold singleton in E;rewrite andb_true_iff,!Z.eqb_eq in E.
 destruct(H b)as[_ Bound];destruct E;lia. Qed.
Lemma rhs_ok env s load r i e : (forall i,models env(s i)(r i)) ->supported s i=true ->
 rhs i=Some e -> bits load r i=val r e.
Proof.
 intros M Form;apply KernelExpressions.rhs_ok;[lia|].
 destruct i;try exact Logic.I;destruct op,b;try exact Logic.I;
 cbn [supported KernelExpressions.operand_ok] in *;try discriminate.
 - now apply Nat.eqb_eq in Form.
 - pose proof(singleton_sound env s r _ (B-1) M Form)as Mask;rewrite Mask;reflexivity.
Qed.
Theorem run_ok env loads load code s r :
 (forall b d,In(b,d)(loads_of code)->models env(loads b d)(load b d)) ->
 (forall i,models env(s i)(r i)) ->check loads code s=true ->
 forall i,models env(arun loads code s i)(run load code r i).
Proof.
 revert s r;induction code as[|ins tail IH];intros s r Mem Reg Check;[exact Reg|].
 cbn [check] in Check;apply andb_true_iff in Check as[Head Tail].
 unfold legal_step in Head.
 repeat rewrite andb_true_iff in Head;destruct Head as[[Enc Form]Legal].
 cbn [arun run];apply IH;[| |exact Tail].
 - intros b disp I;apply Mem;unfold loads_of in *;cbn [flat_map];apply in_or_app;now right.
 - intro i;unfold put;destruct(Nat.eqb _ i);[|apply Reg].
   destruct(encodable_shape ins Enc)as[d a|d g disp|d a b|d a b|d a b|d a b|d a n|d a n|d a b|d high a b|d high a g disp];
   try destruct high;
   cbn [step reads rhs KernelExpressions.rhs legal_rhs supported madd destination] in *;try discriminate;
   try (erewrite (rhs_ok env s) by (eassumption || reflexivity);apply abstract_ok;assumption).
   apply Mem;unfold loads_of;cbn [flat_map reads];now left.
Qed.

Fixpoint numberE base (xs:list expr) := match xs with []=>C 0 | x::tail=>Plus x(Times(C base)(numberE base tail))end.
Lemma numberE_sound env base xs : val env(numberE base xs)=number base(map(val env)xs).
Proof. induction xs;cbn;congruence. Qed.
