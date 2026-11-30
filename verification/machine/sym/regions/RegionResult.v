(* Obligations on a returning region certificate before its memory and
   registers are projected onto the physical machine. *)
From Coq Require Import List ZArith.
From Machine.core.theory Require Export SysV.
From Machine Require Import sym.regions.Blocks.
Definition preserves_sysv (initial final:state) :=
 forall r,In r sysv_saved -> gpr(fst final)r=gpr(fst initial)r.
Definition restores_rsp (initial final:state) :=
 Some(gpr(fst final)4%nat)=option_map Ptr(pointer_at(fst initial)4 8%Z).

(* A successful call has one final state for its ABI, access, byte-memory,
   and arithmetic guarantees. Each certificate supplies its concrete predicates. *)
Record call_result p l initial final (access frame output : Prop) : Prop := {
 did_return : returns p l initial final;
 restored_stack : restores_rsp initial final;
 saved_registers : preserves_sysv initial final;
 allowed_access : access;
 byte_guarantee : frame;
 computed_output : output
}.
Arguments did_return {p l initial final access frame output} _.
Arguments restored_stack {p l initial final access frame output} _.
Arguments saved_registers {p l initial final access frame output} _.
Arguments allowed_access {p l initial final access frame output} _.
Arguments byte_guarantee {p l initial final access frame output} _.
Arguments computed_output {p l initial final access frame output} _.

(* The arithmetic proof finds the return. The frame proof applies to that
   same return, including when the arithmetic specification is conditional. *)
Lemma with_frame p l initial (safe initialized value:state->Prop) :
 (exists final, returns p l initial final /\ restores_rsp initial final /\ value final) ->
 (forall final, returns p l initial final -> preserves_sysv initial final /\ safe final /\ initialized final) ->
 exists final, returns p l initial final /\ restores_rsp initial final /\ preserves_sysv initial final /\
   safe final /\ initialized final /\ value final.
Proof.
 intros (final & Run & SP & V) Frame;destruct (Frame final Run) as [Saved [Safe Init]].
 exists final;auto 7.
Qed.
