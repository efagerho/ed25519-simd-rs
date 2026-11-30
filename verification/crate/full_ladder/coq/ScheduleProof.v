From Coq Require Import List ZArith Lia.
From ProofArithmetic Require Import Radix.
From Curve25519.group Require Import Affine Representation DoubleScalar.
From Ed25519Simd Require Import Wide51.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.WordBounds sym.regions.MemoryGeometry sym.regions.FlatMemory.
From Ed25519Simd.FullLadder Require Import LinkedBytes Program Operands Execution Native Composition Progress Audit.
From Ed25519Simd.FullLadder Require Import FirstStage.
From Machine Require sym.cursors.MappedFetch.
Import ListNotations. Local Open Scope Z_scope.

Fixpoint separate (xs:list (Z*Z)) := match xs with nil=>True | (a,n)::t=>
 Forall (fun p=>disjoint a n (fst p) (snd p)) t /\ separate t end.
(* The control interpreter checks the stack, saved registers, addresses,
   modes, call displacements and branches. Native call observations carry
   the entire accumulator and staged operands across each ABI boundary. *)
Definition execution slide s full out :=
 regs s 9%nat=bits full /\ exists ops cache, run full (pad_of s)=Some ops /\
 native_runs slide (regs s 7%nat) (base_of s) (slide+stage_pc) (pad_of s) s ops
  (ByteRanges.buffer_words (mem s) (regs s 7%nat),ByteRanges.buffer_words (mem s) (base_of s)) (out,cache).

Record schedule_contract : Prop := {
 wrapper_binding : image=symbol_bytes /\ valid=true /\ separate images;
 staging_certificate : SA.stage_contract Ed25519Simd.StageRound.ObjectBytes.symbol_bytes;
 step_certificate : LA.schedule_contract;
 first_stage_call : forall slide s c, placement slide s -> well_formed s ->
   MappedFetch.mapped (mem s) (slide+entry_pc) symbol_bytes ->
   exists u k,StageEntry.entered slide s c u k /\ StageEntry.entry_state slide s u;
 first_stage_return : forall slide s u, placement slide s -> valid_inputs (slide+stage_pc) (pad_of s) s ->
   StageEntry.entry_state slide s u ->
   let '(ip,v):=S.run (slide+stage_pc) u in first_stage_result slide s u ip v;
 seed_execution : forall slide s v c,placement slide s -> well_formed v ->
   regs v 3%nat=regs s 7%nat -> regs v 4%nat=base_of s ->
   MappedFetch.mapped (mem v) (slide+entry_pc) symbol_bytes ->
   exists u ws,NativeSeed.run (slide+entry_pc) v c u ws /\ NativeSeed.result (regs s 7%nat) (base_of s) v u ws;
 full_product : forall slide s full B A, placement slide s ->
   regs s 9%nat=bits full -> valid_inputs (slide+stage_pc) (pad_of s) s ->
   valid_tables s B A ->
   (exists out,execution slide s full out) /\
   forall out,execution slide s full out ->
     strict out /\ (forall j,(j<8)%nat ->
       represents_point full (point_values out j)
        (plus (scale (number 16 (digit_list s 1 j)) B)
              (scale (-number 16 (digit_list s 8 j)) (A j)))) /\
      (full=false -> zero_t out)
}.

Lemma checked_path full pad : In pad [8;24;40;56] -> run full pad=Some(schedule full).
Proof. intros [<-|[<-|[<-|[<-|[]]]]];destruct full;vm_compute;reflexivity. Qed.
Theorem component_checks : schedule_contract.
Proof.
 constructor.
 - split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|]].
   cbv [images separate];repeat match goal with
   | |- _ /\ _=>split | |- Forall _ (_::_)=>constructor
   | |- Forall _ []=>constructor | |- True=>exact I end.
   all: unfold disjoint;vm_compute;intuition discriminate.
 - exact SO.assembled_stage_round_correct.
 - exact Ed25519Simd.LadderStep.ScheduleProof.component_checks.
 - exact FirstStage.entry.
 - exact FirstStage.checked.
 - exact FirstStage.seed.
 - intros slide s full B A P Mode V Tables.
   pose proof (checked_path full _ (entry_alignment _ _ P)) as Trace.
   assert (IPs:forall e,direct e -> word64(slide+continuation e)).
   { destruct (loaded_images _ _ P _ _ (or_introl eq_refl)) as [Fit _].
     unfold fits64 in Fit;assert (N:Z.of_nat(length symbol_bytes)=885+setup_length) by (vm_compute;reflexivity).
     rewrite N in Fit;intros [n| | |f a row|f] D;try contradiction;
     unfold continuation,return_offset,word64;try destruct a;cbv [setup_length defer_double] in *;lia. }
   destruct(safe_exec _ _ _ _ _ _ _ _ (schedule_safe _ _ _ _ _ _ _ _
      (child_layout _ _ P) IPs V Tables full (ByteRanges.buffer_words (mem s) (regs s 7%nat)) (ByteRanges.buffer_words (mem s) (base_of s)))) as [[z R] All].
   split.
   + destruct z as [o c];exists o;split;[exact Mode|exists (schedule full),c;auto].
   + intros out [_ [ops [c [Path R']]]];rewrite Trace in Path;injection Path as <-.
     apply (schedule_correct _ _ _ _ _ V Tables _ _ _ _ _ (All _ R')).
Qed.
