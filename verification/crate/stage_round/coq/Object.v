From Coq Require Import Arith Lia.
From Ed25519Simd.StageRound Require Import ObjectBytes Audit Stage.

Theorem assembled_stage_round_correct : stage_contract symbol_bytes.
Proof.
 constructor;[|exact native_return].
 intros row R;destruct (Nat.lt_ge_cases row 20);[exists Odd,row|destruct (Nat.lt_ge_cases row 35);[exists Base,(row-20)%nat|exists Even,(row-35)%nat]];
  cbn [columns first_row];split;lia.
Qed.
