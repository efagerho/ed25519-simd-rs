(* Every instruction the byte-level interpreter executes is simulated by the
   core instruction it was lowered from. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds
  sym.cursors.LinkedCalls sym.cursors.StoreInstructions sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace.
From Machine Require sym.assembly.IndexedLoad sym.assembly.VectorMoves sym.assembly.QwordRegister sym.cursors.ScalarBytes.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.cursors.ScalarSim sym.cursors.VectorSim.
Import ListNotations.
Local Open Scope Z_scope.

Ltac split_lower H :=
  repeat match type of H with
  | context [option_map _ (L.laddr ?n ?a)] =>
      let A := fresh "A" in destruct (L.laddr n a) eqn:A; cbn [option_map] in H
  | context [match ?x with _ => _ end] =>
      match x with
      | gpr_eqb _ _ => let E := fresh "E" in destruct x eqn:E
      | L.laddr _ _ => let A := fresh "A" in destruct x eqn:A
      | _ => destruct x
      end; cbn [L.lower tuple option_map] in H
  end.

Theorem lower_sim i op : valid i = true -> L.lower i = Some op -> sim i op.
Proof.
  intros V H. destruct i; cbn [L.lower tuple option_map] in H; split_lower H;
  try discriminate; injection H as <-.
  all: try solve [first
    [ apply sim_copy64 | apply sim_copy32 | eapply sim_load64; (eassumption || reflexivity)
    | eapply sim_load32; (eassumption || reflexivity) | eapply sim_store64; (eassumption || reflexivity)
    | eapply sim_load8; (eassumption || reflexivity) | eapply sim_storebyte; (eassumption || reflexivity) | apply sim_store8
    | apply sim_imm32 | apply sim_imm64 | eapply sim_storeimm; (eassumption || reflexivity)
    | apply sim_extend | eapply sim_loadzx8; (eassumption || reflexivity) | eapply sim_lea; (eassumption || reflexivity)
    | apply sim_compare | apply sim_and32 | apply sim_or32 | apply sim_and8
    | apply sim_cmpimm | apply sim_cmp32; reflexivity
    | apply sim_sub64 | apply (sim_add W64) | apply (sim_add W32) | apply sim_andimm
    | eapply sim_cmpmem; (eassumption || reflexivity) | apply sim_inc64 | apply sim_inc32 | apply sim_dec32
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
    | apply sim_row_store | apply sim_output | apply sim_zeroupper
    | apply sim_loady | apply sim_loady'
    | exact (sim_storey true _ _ _ ltac:((eassumption || reflexivity)))
    | exact (sim_storey false _ _ _ ltac:((eassumption || reflexivity))) | apply sim_lowword ]].
  - apply gpr_eqb_eq in E. subst. apply sim_zero32.
  - apply gpr_eqb_eq in E. subst. apply sim_test32.
  - apply gpr_eqb_eq in E. subst. apply sim_test64.
  - apply sim_vshl. cbn [valid] in V. apply andb_true_iff in V as [_ C].
    apply andb_true_iff in C as [C _]. now apply Z.leb_le.
  - apply sim_vshr. cbn [valid] in V. apply andb_true_iff in V as [_ C].
    apply andb_true_iff in C as [C _]. now apply Z.leb_le.
Qed.

