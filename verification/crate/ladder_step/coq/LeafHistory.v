From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.regions.WordBounds
 sym.regions.MemoryGeometry sym.regions.FlatMemory core.theory.WriteTrace.
From Ed25519Simd.LadderStep Require Import LinkedBytes Callees Audit Calls.
From Ed25519Simd.LadderStep Require PointTrace.
Import ListNotations. Local Open Scope Z_scope.

Definition images slide m:=mapped m (slide+wrapper_pc) symbol_bytes /\
 mapped m (slide+double4_pc) doubling_image /\ mapped m (slide+cached_pc) addition_image.
Lemma invoke slide sc pad pt cache a s ret out : 0<=pad -> checked_call slide sc pad pt cache a s ret out -> images slide (mem s) ->
 well_formed out /\ regs out 4%nat=regs s 4%nat+8.
Proof.
 intros Pad [D [W [SP [End [Point [k [Addr Place]]]]]]] [_ [DoubleMap AddMap]].
 assert (Apart:slide+double4_pc<>slide+cached_pc) by (assert (double4_pc<>cached_pc) by (vm_compute;discriminate);lia).
 set(p:=initial a s None).
 assert (Return:forall q,PointTrace.result sc p q ->
    dispatch (slide+double4_pc) (slide+cached_pc) sc pad a s (ip q) (machine q) ->
    well_formed out /\ regs out 4%nat=regs s 4%nat+8).
 { intros q R Actual;destruct(dispatch_unique _ _ sc pad Apart _ _ _ _ _ _ D Actual) as [-> ->].
   destruct (PointTrace.frame _ _ _ R) as [WF [SPq _]];exact (conj WF SPq). }
 destruct k as [|f aff d].
 - change (a=slide+double4_pc) in Addr.
   destruct(PointTrace.double_run (slide+double4_pc) sc pad p Addr DoubleMap W SP End Place)
     as [q [R [_ Actual]]].
   apply (Return q R);rewrite Addr;apply Actual.
 - destruct Place as [Flags [Place _]].
   assert (FA:regs s 2%nat=CachedAddABI.flag_word f /\ regs s 1%nat=CachedAddABI.flag_word aff) by (destruct f,aff;exact Flags).
   destruct FA as [F A].
   assert (At:a=slide+cached_pc) by (destruct f,aff;change (a=slide+(cached_pc+0)) in Addr;lia).
   destruct(PointTrace.add_run (slide+cached_pc) sc pad f aff p At AddMap W SP End F A Place) as [q [R [_ Actual]]].
   apply (Return q R);rewrite At;apply Actual.
Qed.
