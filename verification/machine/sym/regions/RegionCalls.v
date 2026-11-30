(* A caller can resume on the exact CPU exported by a region callee.
   The functional return and the physical run share a byte execution. *)
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.regions.Blocks sym.cursors.LinkedCalls sym.regions.KnownRegisters
 sym.regions.ByteExecution sym.regions.FlatMemory.
From Machine.core Require Bits Step State.
From Machine Require Import sym.regions.Operations sym.regions.RegionABI sym.cursors.Related.

Lemma project p l loc st last before after tracked bytes ret out c bank (run:nat -> State.state -> Prop) :
 known_registers (fst st) -> returns p l st last ->
 byte_execution p l loc tracked bytes st last before after ->
 callee_returns p l loc st before ret out ->
 (forall k j,State.kbit c k j=(j<?64)%nat && bank k j) ->
 (exists n t,run n t /\ State.rip t=Bits.w64(caller_pc loc) /\
    State.kmasks t=State.kmasks c /\ matches loc (fst last) (snd last) after t) ->
 exists n t,run n t /\ State.rip t=Bits.w64 ret /\ related out None bank t.
Proof.
 intros Known Ret Trace Call K (n & t & Run & Back & Masks & M).
 pose proof (proj1 (lift_return _ _ _ _ _ _ _ _ _ Known Ret Trace)) as Out.
 destruct (callee_unique _ _ _ _ _ _ _ _ _ Call Out) as [-> ->].
 exists n,t;split;[exact Run|split;[exact Back|]].
 apply exported;[exact (reaches_known _ _ _ _ (proj1 Ret) Known)|exact M|].
 intros k j;unfold State.kbit;rewrite Masks;apply K.
Qed.
