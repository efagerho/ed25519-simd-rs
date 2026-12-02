(* The fragment listings used by the field and scalar proofs specialize the
   core qword expressions with a mask width and a register per variable. *)
From Coq Require Import ZArith Lia.
From Machine.core Require Import Bits Instr.
From Machine.core.theory Require Import Basics.
From ProofArithmetic.x86 Require Import WordExpressions.
From Machine Require Import sym.assembly.Instructions.
Local Open Scope Z_scope.

Definition rhs (width:Z) (i:instruction) := match i with
 | VMOV _ _ _ _ (VReg a)=>Some (V a)
 | VBIN code dst _ _ a (VReg b)=>binary width code (V dst) (V a) (V b)
 | VSHIFT to_left _ a n=>Some (shift to_left (V a) (Z.of_nat (Z.to_nat n)))
 | _=>None end.

Definition operand_ok width (r:nat->Z) (i:instruction) := match i with
 | VBIN VPXORQ _ _ _ a (VReg b)=>a=b | VBIN VPANDQ _ _ _ _ (VReg b)=>r b=Z.ones width | _=>True end.

Theorem rhs_ok width load r i e : 0<=width -> operand_ok width r i ->
 rhs width i=Some e -> bits load r i=val r e.
Proof.
 intros W H;destruct i;cbn [rhs];try discriminate.
 - destruct b as [b|m|m];try discriminate;intro E;cbn [bits operand_bits].
   eapply (binary_value r width op (V dst) (V a) (V b));[exact W| |exact E|reflexivity..].
   destruct op;cbn [operand_ok operands val] in *;auto;now subst.
 - intros [= <-];cbn [bits];rewrite <-shift_value by lia;now destruct to_left.
 - destruct src;try discriminate;intros [= <-];reflexivity.
Qed.
