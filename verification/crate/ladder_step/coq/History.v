From Machine.core.theory Require StoreEvents.
From Coq Require Import List ZArith Lia.
From Machine.core Require Bits State Step.
From Machine Require sym.cursors.Related sym.cursors.CursorRun sym.cursors.StateView sym.cursors.CoreWrites.
From Ed25519Simd.LadderStep Require CoreRun.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds sym.cursors.WordSemantics
 sym.cursors.StoreInstructions sym.cursors.MappedFetch sym.cursors.StoreHistory sym.regions.RegionResult
 sym.regions.MemoryGeometry sym.regions.ByteMemory core.theory.WriteTrace.
From Ed25519Simd Require Import Wide51 PointResults.
From Curve25519.group Require Representation.
From Ed25519Simd.LadderStep Require Import LinkedBytes Callees Audit Calls Execution LeafHistory.
Import ListNotations. Local Open Scope Z_scope.

Record result {slide:Z} sc pad pt cache full p q:Prop:=Result {
 back:ip q=read_word (mem(machine p)) (regs(machine p) 4%nat);
 stack:regs(machine q) 4%nat=regs(machine p) 4%nat+8;
 saved:forall g,In g sysv_saved -> regs(machine q) g=regs(machine p) g;
 words:well_formed(machine q);
 writes:StoreHistory.extends (writable sc pad pt) p q;
 bound:Wide51.strict(buffer_words(mem(machine q))pt);
 coordinates:has_value (buffer_words(mem(machine q))pt) (result_value full (mem(machine p)) pt cache);
 value:group_result full (mem(machine p)) (mem(machine q)) pt cache;
 omitted:full=false ->forall i j,(i<5)%nat ->(j<8)%nat -> Wide51.cell(buffer_words(mem(machine q))pt)(15+i)%nat j=0;
 core_return:CursorRun.checked (Audit.permissions slide sc pad pt cache) (Audit.store_policy sc pad pt) p q
}.

Theorem checked slide sc pad pt cache full p : ip p=slide+wrapper_pc ->
 images slide (mem(machine p)) -> placement_ok slide sc pad pt cache -> well_formed(machine p) ->
 regs(machine p) 4%nat=sc+1320+pad -> regs(machine p) 7%nat=pt -> regs(machine p) 6%nat=cache ->
 regs(machine p) 2%nat=CachedAddABI.flag_word full -> Wide51.loose_xyz(buffer_words(mem(machine p))pt) ->
 cache_bounds false (buffer_words(mem(machine p))cache) -> cache_bounds true (buffer_words(mem(machine p))(cache+1280)) ->
 cache_bounds false (buffer_words(mem(machine p))(cache+2240)) ->
 exists q,@result slide sc pad pt cache full p q.
Proof.
 intros PC Images Place W SP Pt Cache Mode Bound Odd Base Even.
 destruct(Execution.execute _ _ _ _ _ _ _ Place W SP Pt Cache Mode Bound Odd Base Even)
  as [out [WF [R [Stack [Kept [Frame [Reduced [Math T]]]]]]]].
 set(ret:=read_word (mem(machine p)) (sc+1320+pad)).
 set(bank:=fun (_ _:nat)=>false).
 set(c:=StateView.embed (ip p) (machine p) (carry p) bank).
 pose proof (StateView.embedded (ip p) (machine p) (carry p) bank) as Rel;fold c in Rel.
 destruct (CoreRun.run _ _ _ _ _ Place p ret out c bank R Images W SP Rel
    ltac:(change (Bits.w64 (ip p)=Bits.w64(slide+wrapper_pc));now rewrite PC)) as (n & t & Native & _ & End).
 destruct (StoreEvents.history _ _ _ _ (writable sc pad pt) (mem(machine p)) (mem out)
    (Permissions.run_erases _ _ _ _ _ Native) (fun x H=>proj1(CoreRun.permits sc pad pt x) H)
    (Related.rd_mem _ _ _ _ W Rel) (Related.rd_mem _ _ _ _ WF End)) as (ws & Safe & Replay).
 set(q:=Cursor ret out None (log p++ws)).
 exists q;constructor;try exact WF;try exact Reduced;try exact Math;try exact T;try exact Kept.
   + unfold q,ret;cbn [ip];now rewrite SP.
   + change (regs out 4%nat=regs(machine p) 4%nat+8);now rewrite SP.
   + exists ws;split;[reflexivity|split;[exact Safe|exact Replay]].
   + intros j P A B E J I U V X;eapply Representation.represents_equivalent;[apply (Math j J)|].
     eapply Representation.ladder_represents;eassumption.
   + intros masks u IP Rep;rewrite PC in IP;exact (CoreRun.run _ _ _ _ _ Place p _ _ _ _ R Images W SP Rep IP).
Qed.
