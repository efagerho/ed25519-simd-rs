(* Register-file indices of the general registers, and qword identities
   shared by the scalar operation lemmas of the evaluators. *)
From Coq Require Import ZArith Bool Lia.
From Machine.core Require Import State.
From Machine Require Import sym.assembly.Instructions.
Local Open Scope Z_scope.

Definition gpr_index (g : gpr) : nat := Z.to_nat (gpr_num g).

Lemma gpr_nat_index g : gpr_nat (gpr_index g) = g.
Proof. destruct g; reflexivity. Qed.
Lemma index_range g : (gpr_index g <? 16)%nat = true.
Proof. destruct g; reflexivity. Qed.
Lemma index_gpr_nat b : (b < 16)%nat -> gpr_index (gpr_nat b) = b.
Proof. intro B. do 16 (destruct b as [|b]; [reflexivity|]). lia. Qed.
Lemma index_eqb a b : Nat.eqb (gpr_index a) (gpr_index b) = gpr_eqb b a.
Proof. destruct a, b; reflexivity. Qed.

Lemma sub_zero m x y : 0 <= x < m -> 0 <= y < m -> ((x - y) mod m =? 0) = (x =? y).
Proof.
  intros X Y. destruct (Z.eqb_spec x y) as [->|N].
  - now rewrite Z.sub_diag, Z.mod_0_l by lia.
  - apply Z.eqb_neq. intro H. destruct (Z_lt_ge_dec x y).
    + replace (x - y) with (x - y + m + (-1) * m) in H by ring.
      rewrite Z.mod_add, Z.mod_small in H by lia. lia.
    + rewrite Z.mod_small in H by lia. lia.
Qed.
Lemma land_mod a b n : 0 <= n -> Z.land (a mod 2^n) (b mod 2^n) = Z.land a b mod 2^n.
Proof.
  intro N. rewrite <- !Z.land_ones by exact N.
  rewrite <- Z.land_assoc, (Z.land_comm (Z.ones n)), <- !Z.land_assoc, Z.land_diag.
  now rewrite !Z.land_assoc.
Qed.
