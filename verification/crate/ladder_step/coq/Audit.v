From Ed25519Simd Require Import Wide51.
From Curve25519 Require Import Edwards group.Representation.
From Machine.core.theory Require BlockAccess.
From Machine Require sym.regions.RegionAccess sym.regions.RegionCore.
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import ByteRanges.
From Machine Require Import sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Ed25519Simd Require Import PointFrame.
From Ed25519Simd.CachedAdd Require CachedAddABI.
From Ed25519Simd.LadderStep Require Import LinkedBytes Callees Schedule.
Import ListNotations. Open Scope Z_scope.

Definition wrapper_size := Z.of_nat (length symbol_bytes).

(* The aligned scratch origin and padding describe the space below the
   caller's RSP. All callee frames occupy the same reusable interval. *)
Record placement_ok slide scratch pad point cache : Prop := {
 padding_ok : PointFrame.permitted_padding pad;
 scratch_aligned : scratch mod 64=0;
 stack_fits : fits64 (scratch-16) (1345+pad);
 point_fits : fits64 point 1280;
 cache_fits : fits64 cache 3520;
 point_stack : disjoint point 1280 (scratch-16) (1344+pad);
 cache_stack : disjoint cache 3520 (scratch-16) (1344+pad);
 cache_point : disjoint cache 3520 point 1280;
 code_regions : forall pc size, In (pc,size)
   [(wrapper_pc,wrapper_size);(double4_pc,dsize);(cached_pc,asize)] ->
   fits64 (slide+pc) size /\ disjoint point 1280 (slide+pc) size /\
   disjoint cache 3520 (slide+pc) size /\
   disjoint (scratch-16) (1344+pad) (slide+pc) size
}.
Definition writable scratch pad point x :=
 point<=x<point+1280 \/ scratch-16<=x<scratch+1320+pad.
Definition texts:= [(wrapper_pc,symbol_bytes);(double4_pc,doubling_bytes);(cached_pc,addition_bytes)].
Definition permissions slide sc pad pt cache:=RegionAccess.G.Permissions (BlockAccess.image_byte slide texts)
 (RegionAccess.in_regions [(pt,1280);(cache,3520);(sc-16,1344+pad)]).
Definition store_policy sc pad pt:=RegionCore.buffers_policy pt (pt+1280) (sc-16) (sc+1320+pad).
Definition result_value full initial point cache j :=
 ladder_formula full (Wide51.point_values(buffer_words initial point)j)
  (cache_values false (buffer_words initial cache) j) (cache_values true (buffer_words initial (cache+1280)) j)
  (cache_values false (buffer_words initial (cache+2240)) j).

Definition group_result full before after point cache :=
 forall j P Odd Base Even, (j<8)%nat ->
 represents_xyz (point_values (buffer_words before point) j) P ->
 represents_cache (cache_values false (buffer_words before cache) j) Odd ->
 represents_cache (cache_values true (buffer_words before (cache+1280)) j) Base ->
 represents_cache (cache_values false (buffer_words before (cache+2240)) j) Even ->
 represents_point full (point_values (buffer_words after point) j)
   (ladder_sum P Odd Base Even).

(* The production ABI from its first instruction through the outer RET. *)
Definition ladder_contract := forall slide sc pad full s,
 let pt:=State.reg s State.RDI in let cache:=State.reg s State.RSI in
 placement_ok slide sc pad pt cache ->
 (forall base raw,In (base,raw) texts -> Program.loaded s (slide+base) raw) ->
 State.rip s=Bits.w64(slide+wrapper_pc) -> State.reg s State.RSP=sc+1320+pad ->
 State.reg s State.RDX=CachedAddABI.flag_word full -> loose_xyz (RegionCore.words s pt) ->
 cache_bounds false (RegionCore.words s cache) -> cache_bounds true (RegionCore.words s (cache+1280)) ->
 cache_bounds false (RegionCore.words s (cache+2240)) ->
 RegionCore.checked_routine (permissions slide sc pad pt cache) (store_policy sc pad pt) s (fun t=>
   strict (RegionCore.words t pt) /\
   has_value (RegionCore.words t pt) (result_value full (State.byte s) pt cache) /\
   (full=false -> forall i j,(i<5)%nat -> (j<8)%nat -> cell (RegionCore.words t pt) (15+i)%nat j=0) /\
   group_result full (State.byte s) (State.byte t) pt cache).

Lemma permits sc pad pt x : State.writable (store_policy sc pad pt) x=true <-> writable sc pad pt x.
Proof. unfold store_policy,RegionCore.buffers_policy,writable;cbn [State.writable];now rewrite Bool.orb_true_iff,!RegionCore.between_spec. Qed.
