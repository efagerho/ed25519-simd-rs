(* Arithmetic expressions for the result of an unmasked qword operation.
   An expression may be used by any interval or polynomial interpreter. *)
From Coq Require Import ZArith Lia.
From ProofArithmetic Require Export Expressions.
From Machine.core Require Import Bits Instr State Step.
From Machine.core.theory Require Import Basics Reads.
Local Open Scope Z_scope.

Definition madd_expr (high:bool) acc a b :=
 let p:=Times (Rem a (2^52)) (Rem b (2^52)) in
 Rem (Plus acc (if high then Quot p (2^52) else Rem p (2^52))) (2^64).

Lemma madd_value r high acc a b :
 madd52 high (val r acc) (val r a) (val r b) = val r (madd_expr high acc a b).
Proof. rewrite madd52_parts;destruct high;reflexivity. Qed.

Definition binary width op acc a b := match op with
 | VPADDQ=>Some (Rem (Plus a b) (2^64))
 | VPSUBQ=>Some (Rem (Plus a (Times (C (-1)) b)) (2^64))
 | VPMULLQ=>Some (Rem (Times a b) (2^64))
 | VPXORQ=>Some (C 0) | VPANDQ=>Some (Rem a (2^width))
 | VPMADD52LUQ=>Some (madd_expr false acc a b)
 | VPMADD52HUQ=>Some (madd_expr true acc a b)
 | _=>None end.

Definition operands width op a b : Prop := match op with
 | VPXORQ=>a=b | VPANDQ=>b=Z.ones width | _=>True end.

Lemma binary_value env width op acc a b result j old left right :
 0<=width -> operands width op (val env a) (val env b) ->
 binary width op acc a b=Some result ->
 old j=val env acc -> left j=val env a -> right j=val env b ->
 vbin_lane op old left right j=val env result.
Proof.
 intros Width Form E O A B;destruct op;cbn [binary] in E;try discriminate;
 injection E as <-;cbn [vbin_lane];rewrite ?O,?A,?B;try reflexivity.
 all: try apply madd_value.
 all: cbn [operands] in Form;try (rewrite Form;apply Z.lxor_nilpotent);try (rewrite Form;apply Z.land_ones,Width).
Qed.

(* The destination of the actual core step reads back this expression. *)
Theorem register_step env width op dst a b j result pol next s :
 0<=width -> operands width op (lane s a j) (lane s b j) ->
 binary width op (V dst) (V a) (V b)=Some result ->
 (forall r,env r=lane s r j) ->
 exists t,exec pol (VBIN op dst 0 false a (VReg b)) next s=Some t /\
 lane t dst j=w64 (val env result).
Proof.
 intros W Form E Values;eexists;split;[reflexivity|].
 rewrite lane_with_pc,lane_set_vec_same;f_equal;cbn [masked enabled vsrc_value].
 eapply (binary_value env width op (V dst) (V a) (V b));[exact W|cbn [val];now rewrite !Values|exact E| | |];
   cbn [val];symmetry;apply Values.
Qed.

Definition shift (left:bool) a count := if left
 then Rem (Times a (C (2^count))) (2^64) else Quot a (2^count).

Lemma shift_value env (left:bool) a count : 0<=count ->
 (if left then w64 (Z.shiftl (val env a) count) else Z.shiftr (val env a) count)
 = val env (shift left a count).
Proof. intro C;destruct left;cbn [shift val];now rewrite ?Z.shiftl_mul_pow2,?Z.shiftr_div_pow2 by exact C. Qed.
