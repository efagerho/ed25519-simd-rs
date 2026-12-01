From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.Instructions.
From Machine.core Require Bits State Instr Step.

Import ListNotations.

(* Track which register values two executions agree on. XOR of a register
   with itself is independent of its old value. *)
Definition same_operand (mem : nat -> Z -> bool) (known:nat -> bool) (b : Instr.vsrc) :=
 match b with
 | Instr.VReg a => known a
 | Instr.VMem (Instr.Mem g None d) => mem (Z.to_nat (State.gpr_num g)) (Step.disp_value 64 d)
 | _ => true end.
Definition same_result (mem : nat -> Z -> bool) (known:nat -> bool) (i : instruction) :=
 match i with
 | Instr.VMOV _ _ _ _ b => same_operand mem known b
 | Instr.VSHIFT _ _ a _ => known a
 | Instr.VBIN op dst _ _ a b =>
   match op, b with
   | Instr.VPXORQ, Instr.VReg b => Nat.eqb a b || (known a && known b)
   | (Instr.VPMADD52LUQ | Instr.VPMADD52HUQ | Instr.VPERMT2Q), _ =>
     known dst && known a && same_operand mem known b
   | _, _ => known a && same_operand mem known b end
 | _ => known 0%nat end.
Fixpoint agreement mem code known := match code with
 | [] => known
 | i::rest => agreement mem rest (put known (destination i) (same_result mem known i)) end.
Lemma same_result_sound mem known i l1 l2 r1 r2 :
 (forall b d, mem b d = true -> l1 b d = l2 b d) ->
 (forall i, known i = true -> r1 i = r2 i) ->
 same_result mem known i = true -> bits l1 r1 i = bits l2 r2 i.
Proof.
 intros L R.
 assert (S : forall b, same_operand mem known b = true -> operand_bits l1 r1 b = operand_bits l2 r2 b).
 { intros [a|[g [ix|] d|rel]|a]; cbn [same_operand operand_bits]; auto. }
 destruct i; cbn [same_result bits]; auto.
 - destruct op, b as [b|m|m]; cbn [Step.vbin_lane Bits.unpack_source Nat.even]; intro H;
   repeat rewrite Bool.andb_true_iff in H;
   try (decompose [and] H; repeat match goal with
     | K : known _ = true |- _ => rewrite (R _ K); clear K
     | K : same_operand _ _ _ = true |- _ => rewrite (S _ K); clear K end; reflexivity).
   destruct (Nat.eqb a b) eqn:E.
   + apply Nat.eqb_eq in E; subst. cbn [operand_bits]. now rewrite !Z.lxor_nilpotent.
   + apply Bool.andb_true_iff in H as [A B]. cbn [operand_bits]. now rewrite (R _ A),(R _ B).
 - intro H. destruct to_left; now rewrite (R _ H).
Qed.
Lemma agreement_sound mem code known l1 l2 r1 r2 :
 (forall b d, mem b d = true -> l1 b d = l2 b d) ->
 (forall i, known i = true -> r1 i = r2 i) ->
 forall i, agreement mem code known i = true -> run l1 code r1 i = run l2 code r2 i.
Proof.
 intro L; revert known r1 r2; induction code as [|ins rest IH];
 intros known r1 r2 R; cbn [agreement run]; auto.
 apply IH. intros j. unfold put. destruct (Nat.eqb _ j); [apply same_result_sound; assumption | apply R].
Qed.
Lemma untouched l code r i :
 forallb (fun ins => negb (Nat.eqb (destination ins) i)) code = true ->
 run l code r i = r i.
Proof.
 revert r; induction code as [|ins rest IH]; intros r H; cbn [run]; auto.
 apply Bool.andb_true_iff in H as [D H]. rewrite IH by exact H.
 apply Bool.negb_true_iff in D. unfold put; now rewrite D.
Qed.
