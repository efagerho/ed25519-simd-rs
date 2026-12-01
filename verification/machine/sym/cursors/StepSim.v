(* Every instruction the byte-level interpreter steps is simulated by the
   same instruction on the core. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.cursors.StoreInstructions sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace.
From Machine Require sym.cursors.ScalarBytes.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.cursors.ScalarSim sym.cursors.VectorSim.
Import ListNotations.
Local Open Scope Z_scope.

Theorem step_sim i : valid i = true -> sim i.
Proof.
  intro V. destruct (L.supported i) eqn:S.
  2:{ intros o off n s carry ks c t ws pol W R H.
      rewrite (L.step_supported _ _ _ _ _ _ _ H) in S. discriminate S. }
  revert S V. destruct i; cbn [L.supported]; try discriminate;
  repeat match goal with |- context [match ?x with _ => _ end] =>
    is_var x; destruct x; cbn [L.supported]; try discriminate end;
  intros S V;
  repeat match goal with x : width |- _ => destruct x | x : bool |- _ => destruct x end;
  try solve [first
    [ apply sim_copy64 | apply sim_copy32 | apply sim_load64 | apply sim_load32 | apply sim_store64
    | apply sim_load8 | apply sim_storebyte | apply sim_imm32 | apply sim_imm64 | apply sim_storeimm
    | apply sim_extend | apply sim_loadzx8 | apply sim_lea
    | apply sim_compare | apply sim_and32 | apply sim_or32 | apply sim_and8 | apply sim_cmp32
    | apply sim_sub64 | apply (sim_add W64) | apply (sim_add W32) | apply sim_andimm
    | apply sim_cmpmem | apply sim_inc64 | apply sim_inc32 | apply sim_dec32
    | apply sim_not32 | apply sim_shl32 | apply sim_shr32 | apply sim_shr1
    | apply sim_cmovb | apply sim_setne | apply sim_push | apply sim_pop | apply sim_call
    | apply sim_ret | apply sim_jmp | apply sim_jcc
    | apply sim_bcast_r | apply sim_bcast_rip
    | apply sim_vadd | apply sim_vsub | apply sim_vmul | apply sim_vxor | apply sim_vand
    | exact (sim_vmadd true _ _ _) | exact (sim_vmadd false _ _ _) | apply sim_vor
    | apply sim_vpermt2 | exact (sim_unpack true _ _ _) | exact (sim_unpack false _ _ _)
    | exact (sim_vmemarith false _ _ _ _) | exact (sim_vmemarith true _ _ _ _)
    | apply sim_vsubrip | apply sim_shuffle | apply sim_inserty | apply sim_extract
    | apply sim_vcopy | apply sim_valignedrip | apply sim_row_load | apply sim_loadz
    | apply sim_row_store | apply sim_output | apply sim_zeroupper | apply sim_loady
    | exact (sim_storey true _ _ _ _) | exact (sim_storey false _ _ _ _) | apply sim_lowword ]];
  try (rewrite L.same_reg_eqb in S; apply gpr_eqb_eq in S; subst;
       first [apply sim_zero32 | apply sim_test32 | apply sim_test64]);
  try (apply sim_cmpimm; cbn [valid valid_imm] in V; now apply andb_true_iff in V as [V _]);
  apply sim_vshift; cbn [valid] in V; apply andb_true_iff in V as [_ C];
  apply andb_true_iff in C as [C _]; now apply Z.leb_le.
Qed.
