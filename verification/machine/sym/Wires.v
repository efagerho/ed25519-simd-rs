(* Facts about circuits as the walker grows them: appending a gate leaves
   the value of every argument that refers to earlier wires unchanged, and
   the new wire denotes its gate applied to the values before it. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require State.
From Machine.core.theory Require BitWords.
From Machine.sym Require Circuit CircuitFacts.
Import ListNotations.
Local Open Scope Z_scope.

Module MT := Circuit.

Lemma evaluate_app lane gs : forall g n inp ini w,
  MT.evaluate lane (gs ++ [g]) n inp ini w =
  let w' := MT.evaluate lane gs n inp ini w in
  Instructions.put w' (n + length gs)%nat (MT.denote (MT.operand lane inp ini w') g).
Proof.
  induction gs as [|h gs IH]; intros g n inp ini w; cbn [app MT.evaluate length].
  - now rewrite Nat.add_0_r.
  - rewrite IH. cbv zeta. now replace (S n + length gs)%nat with (n + S (length gs))%nat by lia.
Qed.

Lemma operand_put lane inp ini w n x a : CircuitFacts.earlier n a = true ->
  MT.operand lane inp ini (Instructions.put w n x) a = MT.operand lane inp ini w a.
Proof.
  induction a as [| | | i | p IH]; cbn [CircuitFacts.earlier MT.operand]; intro E; try reflexivity.
  - unfold Instructions.put. apply Nat.ltb_lt in E. now rewrite (proj2 (Nat.eqb_neq n i)) by lia.
  - now rewrite IH.
Qed.

Definition value lane gs inp ini a := MT.value lane gs (inp lane) (ini lane) a.

(* An argument that refers only to the first [length gs] wires keeps its
   value when a gate is appended. *)
Lemma value_app lane gs g inp ini a : CircuitFacts.earlier (length gs) a = true ->
  value lane (gs ++ [g]) inp ini a = value lane gs inp ini a.
Proof.
  intro E. unfold value, MT.value. rewrite evaluate_app. cbv zeta. now apply operand_put.
Qed.

(* The appended wire denotes its gate over the earlier values. *)
Lemma value_new lane gs g inp ini :
  value lane (gs ++ [g]) inp ini (MT.Wire (length gs)) =
  MT.denote (value lane gs inp ini) g.
Proof.
  unfold value, MT.value. rewrite evaluate_app. cbv zeta. cbn [MT.operand].
  unfold Instructions.put. now rewrite Nat.eqb_refl.
Qed.

Lemma earlier_mono n m a : (n <= m)%nat -> CircuitFacts.earlier n a = true -> CircuitFacts.earlier m a = true.
Proof.
  intro L. induction a as [| | | i | p IH]; cbn [CircuitFacts.earlier]; intro E; try reflexivity.
  - apply Nat.ltb_lt in E. apply Nat.ltb_lt. lia.
  - now apply IH.
Qed.

(* The inputs a trace can read. A trace whose circuits read only the
   input rows [used] allows has the same result for any two input
   functions that agree on those rows. *)
Section Inputs.
Variable used : nat -> nat -> bool.

Fixpoint reads (a : MT.arg) : bool :=
  match a with MT.Input b r => used b r | MT.UpperCleared p => reads p | _ => true end.
Definition gate_reads (g : MT.gate) : bool := forallb reads (CircuitFacts.arguments g).
Definition circuit_reads (gs : MT.circuit) : bool := forallb gate_reads gs.
Fixpoint trace_reads {A} (t : MT.trace A) : bool :=
  match t with
  | MT.Fault => true
  | MT.Written _ rest => trace_reads rest
  | MT.Exit gs a _ => circuit_reads gs && reads a
  | MT.Branch gs a _ yes no => circuit_reads gs && reads a && trace_reads yes && trace_reads no
  end.

Section Agree.
Variables (input input' : nat -> nat -> Z) (ini : nat -> Z) (lane : nat).
Hypothesis agree : forall b r, used b r = true -> input b r = input' b r.

Lemma operand_inputs w w' a : (forall i, w i = w' i) -> reads a = true ->
  MT.operand lane input ini w a = MT.operand lane input' ini w' a.
Proof.
  intro W. induction a as [| b r | | i | p IH]; cbn [reads MT.operand]; intro R; try reflexivity.
  - now apply agree.
  - apply W.
  - now rewrite IH.
Qed.

Lemma denote_inputs (v v' : MT.arg -> Z) g : gate_reads g = true ->
  (forall a, reads a = true -> v a = v' a) -> MT.denote v g = MT.denote v' g.
Proof.
  unfold gate_reads. intros R E.
  destruct g; cbn [CircuitFacts.arguments forallb] in R; rewrite ?andb_true_r in R; cbn [MT.denote];
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [? ?]
    end;
    repeat match goal with H : reads ?a = true |- _ => rewrite (E a H); clear H end; reflexivity.
Qed.

Lemma evaluate_inputs gs : forall n w w', (forall i, w i = w' i) -> circuit_reads gs = true ->
  forall i, MT.evaluate lane gs n input ini w i = MT.evaluate lane gs n input' ini w' i.
Proof.
  induction gs as [|g gs IH]; intros n w w' W R; cbn [MT.evaluate]; [exact W|].
  cbn [circuit_reads forallb] in R. apply andb_true_iff in R as [Rg Rs].
  apply IH; [|exact Rs]. intro i. unfold Instructions.put. destruct (Nat.eqb n i); [|apply W].
  apply denote_inputs; [exact Rg|]. intros a A. now apply operand_inputs.
Qed.

Lemma value_inputs gs a : circuit_reads gs = true -> reads a = true ->
  MT.value lane gs input ini a = MT.value lane gs input' ini a.
Proof.
  intros R A. unfold MT.value. apply operand_inputs; [|exact A].
  now apply evaluate_inputs.
Qed.
End Agree.

Lemma result_inputs {A} (t : MT.trace A) input input' ini : trace_reads t = true ->
  (forall j b r, used b r = true -> input j b r = input' j b r) ->
  MT.result t input ini = MT.result t input' ini.
Proof.
  intros R E.
  assert (Mv : forall gs a, circuit_reads gs = true -> reads a = true ->
                 MT.mask_value gs a input ini = MT.mask_value gs a input' ini).
  { intros gs a G Ra. unfold MT.mask_value. apply BitWords.pack_bits_ext. intros j _.
    apply value_inputs; [|exact G|exact Ra]. apply E. }
  induction t as [|gs a x|gs a imm yes IHy no IHn|w rest IH]; cbn [trace_reads MT.result] in *.
  - reflexivity.
  - apply andb_true_iff in R as [G Ra]. now rewrite Mv.
  - apply andb_true_iff in R as [R Rn]. apply andb_true_iff in R as [R Ry].
    apply andb_true_iff in R as [G Ra]. rewrite (Mv gs a G Ra).
    destruct (_ =? imm); [exact (IHy Ry)|exact (IHn Rn)].
  - exact (IH R).
Qed.
End Inputs.
