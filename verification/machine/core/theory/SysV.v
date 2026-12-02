From Coq Require Import List ZArith.
From Machine.core Require Import State Bits.
Import ListNotations.
Local Open Scope Z_scope.

Definition callee_saved:=[RBX;RBP;R12;R13;R14;R15].
Definition sysv_saved := Eval compute in map (fun g=>Z.to_nat (gpr_num g)) callee_saved.
Lemma saved_number g : In (Z.to_nat (gpr_num g)) sysv_saved <-> In g callee_saved.
Proof. destruct g;cbv [sysv_saved callee_saved In gpr_num];intuition discriminate. Qed.

Definition returns_to s t :=
 rip t=load 8 s (reg s RSP) /\ reg t RSP=w64(reg s RSP+8) /\
 forall g,In (Z.to_nat (gpr_num g)) sysv_saved -> reg t g=reg s g.
