(* Each deferred point routine on the core machine: the region result of
   [Concrete] lifted to a checked run that returns to the caller. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.regions.Blocks sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.RegionResult.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program Images.
From Machine Require Import sym.regions.Transfers sym.regions.Buffers sym.regions.Operations sym.regions.RegionRun sym.regions.RegionCore.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.Double4 Require Native.
From Ed25519Simd.CachedAdd Require CachedAddABI Native.
From Ed25519Simd.Point Require Import AddPath Frame Concrete Audit.
Local Open Scope Z_scope.
Local Notation gn g := (Z.to_nat (gpr_num g)) (only parsing).

Lemma located_rsp k s : entry_rsp (located k s) (pad s)=reg s RSP.
Proof. unfold entry_rsp;change (reg s RSP-1288-pad s+1288+pad s=reg s RSP);ring. Qed.

Lemma located_rows k s : placement_ok k (located k s) (pad s) ->
 addresses (located k s) (layout_for k) /\
 RegionAccess.vectors (located k s) (layout_for k)
   (RegionAccess.in_regions (read_regions (located k s) (pad s) (operands k (located k s)))) /\
 forall a,return_ok (layout_for k) a=true -> w64 (address_of (located k s) a)=address_of (located k s) a.
Proof.
 destruct k as [b|m];cbn [placement_ok layout_for operands].
 - intro Place;split;[exact (Double4.Native.rows _ _ _ Place)|split;[exact (Double4.Native.readable_rows _ _ _ Place)|]].
   exact (point_slots (fun _ _=>Unmapped) _ _ _ (fun _ _=>I) Place).
 - intros [Point [Cache _]].
   split;[exact (CachedAdd.Native.rows _ _ _ _ Point Cache)|split;[exact (CachedAdd.Native.readable_rows _ _ _ _ Point Cache)|]].
   exact (CachedAdd.Native.slots _ _ _ _ Point).
Qed.

Theorem native k : certificate (body k) (Blocks.image (body k)) -> forallb keeps_stack (sites (body k))=true -> call k.
Proof.
 intros Cert Stack s loc gap Load Place Mode.
 pose proof (place_point _ _ _ Place) as Point.
 destruct (located_rows k s Place) as [Rows [Vectors Slots]].
 assert (Args:arguments k loc gap (RegionCore.regs s)).
 { split;[exact (eq_sym (located_rsp k s))|split;[reflexivity|]].
   destruct k as [b|[f a|]];cbn [mode_registers] in Mode;[exact I| |split;[reflexivity|exact I]].
   split;[reflexivity|exact Mode]. }
 assert (Ret:read_word (byte s) (RegionCore.regs s 4%nat)=caller_pc loc) by apply reads_any.
 destruct (concrete_correct k loc gap (RegionCore.regs s) (RegionCore.vectors s) (State.zf s) (byte s) Place
   (fun r=>w64_range _) (fun j r _=>w64_range _) (bytes_valid s) Args Ret) as [At [Reg [final [after [es [_ Call]]]]]].
 set (initial:=from_values k loc gap (RegionCore.regs s) (RegionCore.vectors s) (State.zf s) (byte s)) in *.
 destruct (RegionCore.call (body k) (layout_for k) loc (policy loc gap) (tracked k gap) (Blocks.image (body k)) (writable_byte loc gap)
   initial final after s _ _ Cert (readonly_point _ _ _ Point) Rows
   ltac:(destruct k;intros a H;exact H) Slots
   (aligned_point _ _ loc _ gap (fst initial) Point Stack ltac:(destruct k as [[]|[[] []|]];reflexivity))
   (buffers_allow _ _ _ _)
   (one_image _ _ Load ltac:(exact (proj1 (proj2 (proj2 (proj2 (proj2 Point)))))))
   ltac:(rewrite At;change (rip s=w64 (rip s-entry_offset k+(destination k-base_pc k)));
         replace (rip s-entry_offset k+(destination k-base_pc k)) with (rip s) by (unfold entry_offset;ring);
         symmetry;apply w64_idem)
   eq_refl ltac:(intros g;apply (known_value loc _ _ (Reg (gn g))))
   ltac:(split;[intro g;apply entry_register,Reg|];split;
     [intros b H;destruct k as [[]|[[] []|]];first [exact H|discriminate H]|];split;[intros j z J|intro x];reflexivity) Call)
   as [n [t [Run [Back Bytes]]]].
 exists n,t. split.
 { apply (RegionAccess.checked Run),PointCore.permitted_reads;[exact Point| |exact Vectors].
   destruct k as [[]|[[] []|]];reflexivity. }
 split;[exact Back|].
 eapply math_ext;[intros i I;reflexivity|intros i I;reflexivity|intros i I;apply (words_eq _ _ Bytes)|exact (computed_output Call)].
Qed.
