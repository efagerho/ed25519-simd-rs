From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.RegionResult.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program Images.
From Machine Require Import sym.assembly.ScalarFacts sym.regions.Transfers sym.regions.Buffers sym.regions.Operations sym.regions.RegionRun sym.regions.RegionCore.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.CachedAdd Require Import CachedAddABI CachedAddMemory CachedAddBytes CachedAddSpec.
From Ed25519Simd.CachedAdd Require FrameProof.
From Ed25519Simd.CachedAdd Require Import Program Audit.
From Ed25519Simd.CachedAdd Require Logical ReadFootprint.
Local Open Scope Z_scope.

Lemma rows loc affine gap size : point_placement loc size gap ->
 fits64 (origin loc cached) (cache_length affine) -> addresses loc (abi_layout affine).
Proof.
 intros Point Cache. intros [r d] w W. pose proof (FrameProof.mapped_vector affine gap _ (vector_readable _ _ _ W)) as V.
    destruct Point as [Pad [P [St _]]]. pose proof (padding_range _ Pad).
    apply w64_small. unfold vector_in in V;cbn [fst snd] in V. unfold address_of,fits64 in *;cbn [fst snd].
    destruct V as [V|[V|V]];destruct V as [-> [Lo [Hi _]]];lia.
Qed.

Lemma slots loc size gap affine : point_placement loc size gap ->
 forall a,return_ok (abi_layout affine) a=true -> w64 (address_of loc a)=address_of loc a.
Proof.
 intro Point;unfold abi_layout;apply (point_slots _ loc size gap);
   [intros r i;destruct (_ && _)%bool;exact I|exact Point].
Qed.

Lemma readable_rows loc affine gap size : point_placement loc size gap ->
 fits64 (origin loc cached) (cache_length affine) ->
 RegionAccess.vectors loc (abi_layout affine) (RegionAccess.in_regions (read_regions loc gap (operand loc affine))).
Proof.
 intros Point Cache.
 intros a A;destruct (FrameProof.mapped_vector affine gap a A) as [S|[P|C]].
 - apply (row_span loc gap _ _ a Point);now left.
 - apply (row_span loc gap _ _ a Point);now right.
 - eapply RegionAccess.vector_region;[|exact Cache|exact C];cbn [read_regions operand List.app List.In];tauto.
Qed.

Theorem certified p raw : certificate p raw -> forallb keeps_stack (sites p)=true ->
  (forall full affine, concrete_cached_add_contract full affine p (Z.of_nat (length raw))) -> call raw.
Proof.
  intros Cert Stack Old full affine s Load Place Full Affine.
  set (loc := location s (reg s RSI)) in *. set (gap := pad s) in *.
  set (initial := entry_from_bytes full affine loc gap (regs s) (vectors s) (zf s) (byte s)).
  assert (Entry : concrete_entry full affine loc (Z.of_nat (length raw)) gap (regs s) (vectors s) (byte s)).
  { constructor; try apply Place; try apply bytes_valid; try (intros;apply w64_range); try reflexivity.
    - exact (eq_sym (sp _ _)).
    - exact Full.
    - exact Affine.
    - unfold loc,gap; rewrite sp;apply reads_any. }
  destruct (concrete_entry_representable _ _ _ _ _ _ _ (zf s) _ Entry) as [_ [_ [_ Reg]]].
  destruct (Old _ _ _ _ _ _ (zf s) _ Entry) as [_ [final [after Call]]].
  destruct Place as [Point [Cache _]].
  pose proof (rows loc affine gap _ Point Cache) as Rows.
  destruct (RegionCore.call p (abi_layout affine) loc (policy loc gap) (mapped affine gap) raw (writable_byte loc gap)
    initial final after s _ _ Cert (readonly_point _ _ _ Point) Rows (fun a H=>H) (slots _ _ _ _ Point)
    (aligned_point p _ loc _ gap (fst initial) Point Stack eq_refl) (buffers_allow _ _ _ _)
    (one_image _ _ Load ltac:(exact (proj1 (proj2 (proj2 (proj2 (proj2 Point)))))))
    ltac:(change (rip s = w64 (rip s+0));rewrite Z.add_0_r;symmetry;apply w64_idem)
    eq_refl ltac:(intros g; apply (known_value loc _ _ (Reg (gpr_index g))))
    ltac:(split; [intro g;apply entry_register,Reg|]; split; [intros b H;exact H|];split;[intros j z J|intro x];reflexivity) Call)
    as [k [t [Run [Back Bytes]]]].
  exists k,t. split.
  { apply (RegionAccess.checked Run),PointCore.permitted_reads;[exact Point|reflexivity|].
    exact (readable_rows loc affine gap _ Point Cache). }
 split; [exact Back|].
  eapply spec_ext; [intros;reflexivity|intros;reflexivity|intros;apply (words_eq _ _ Bytes)|exact (computed_output Call)].
Qed.

Lemma region_result size full affine : concrete_cached_add_contract full affine add_cached_program size.
Proof.
 apply concrete_contract_from_logical;[|intros;eapply ReadFootprint.cache_correct;eassumption].
 intros initial pad Entry;eapply RegionResult.with_frame.
 - eapply Logical.cached_add_returns_correct;exact Entry.
 - intros final Run;eapply FrameProof.cached_add_frame_correct;eassumption.
Qed.
