(* The fragment listings used by the field and scalar proofs specialize the
   core qword expressions with a mask width and a register per variable. *)
From Coq Require Import ZArith Lia.
From Machine.core Require Import Bits Instr.
From Machine.core.theory Require Import Basics.
From ProofArithmetic.x86 Require Import WordExpressions.
From Machine Require Import sym.assembly.Instructions.
Local Open Scope Z_scope.

Definition rhs (width:Z) dst op :=
 let bin code a b := binary width code (V dst) (V a) (V b) in
 match op with
 | Load _ _ | MaddMem _ _ _ _=>None | Copy a=>Some (V a)
 | Xor a b=>bin VPXORQ a b | And a b=>bin VPANDQ a b
 | Add a b=>bin VPADDQ a b | Sub a b=>bin VPSUBQ a b | Mul a b=>bin VPMULLQ a b
 | Shl a n=>Some (shift true (V a) (Z.of_nat n))
 | Shr a n=>Some (shift false (V a) (Z.of_nat n))
 | Madd high a b=>Some (madd_expr high (V dst) (V a) (V b)) end.

Definition operand_ok width (r:nat->Z) op := match op with
 | Xor a b=>a=b | And _ b=>r b=Z.ones width | _=>True end.

Theorem rhs_ok width load r dst op e : 0<=width -> operand_ok width r op ->
 rhs width dst op=Some e -> bits load r dst op=val r e.
Proof.
 intros W H;destruct op;cbn [rhs binary];intro E;try discriminate;injection E as <-;
 cbn [bits operand_ok] in *;try subst b;try reflexivity.
 all: unfold vpaddq,vpsubq,vpmullq,vpsllq,vpsrlq;rewrite ?low64_w64.
 all: try (rewrite H;apply Z.land_ones,W).
 all: try apply Z.lxor_nilpotent;try reflexivity.
 - apply (shift_value r true (V a));lia.
 - apply (shift_value r false (V a));lia.
 - exact (madd_value r high (V dst) (V a) (V b)).
Qed.
