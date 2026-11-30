(* Clearing the low address bits implements alignment for any word address. *)
From Coq Require Import ZArith Lia Ring.
Local Open Scope Z_scope.

Theorem clear_low_bits x n : 0<=n ->
 Z.land x (Z.lnot (Z.ones n))=x-x mod (2^n).
Proof.
 intros N;rewrite <-Z.ldiff_land,Z.ldiff_ones_r,Z.shiftl_mul_pow2,Z.shiftr_div_pow2 by lia.
 pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) N).
 pose proof (Z.div_mod x (2^n) ltac:(lia));lia.
Qed.

Corollary and_rsp_64 x : Z.land x (-64)=x-x mod 64.
Proof. apply (clear_low_bits x 6);lia. Qed.

Corollary aligned_region_and origin offset : origin mod 64=0 ->
 Z.land (origin+offset)(-64)=origin+(offset-offset mod 64).
Proof.
 intro A;rewrite and_rsp_64,Z.add_mod by lia;rewrite A,Z.add_0_l,Z.mod_mod by lia;ring.
Qed.
