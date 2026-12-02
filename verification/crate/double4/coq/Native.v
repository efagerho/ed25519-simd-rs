From Coq Require Import List ZArith Lia.
From Machine Require Import sym.regions.Blocks sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.RegionResult.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program Images.
From Machine Require Import sym.regions.Transfers sym.regions.Buffers sym.regions.Operations sym.regions.RegionRun sym.regions.RegionCore.
From Ed25519Simd Require Import PointFrame PointCore.
From Ed25519Simd.Double4 Require Import Double4ABI Double4Memory Double4Bytes Double4Spec.
From Ed25519Simd.Double4 Require FrameProof.
From Ed25519Simd.Double4 Require Import Program Audit.
From Ed25519Simd.Double4 Require Logical ReadFootprint.
Local Open Scope Z_scope.
Local Notation gn g := (Z.to_nat (gpr_num g)) (only parsing).

Lemma rows loc size gap : point_placement loc size gap -> addresses loc abi_layout.
Proof.
  intro Place. intros [r d] w W. pose proof (FrameProof.mapped_vector gap _ (vector_readable _ _ _ W)) as V.
    destruct Place as [Pad [P [St _]]]. pose proof (padding_range _ Pad).
    apply w64_small. unfold vector_in in V;cbn [fst snd] in V. unfold address_of,fits64 in *;cbn [fst snd].
    destruct V as [[-> [Lo [Hi _]]]|[-> [Lo [Hi _]]]];lia.
Qed.

Lemma readable_rows loc gap size : point_placement loc size gap ->
 RegionAccess.vectors loc abi_layout (RegionAccess.in_regions (read_regions loc gap nil)).
Proof.
 intros Place a A;apply (row_span loc gap _ nil a Place),(FrameProof.mapped_vector gap),A.
Qed.

Theorem certified p raw : certificate p raw -> forallb keeps_stack (sites p)=true ->
  concrete_double4_contract p (Z.of_nat (length raw)) -> call raw.
Proof.
  intros Cert Stack Old s Load Place. set (loc := location s 0) in *. set (gap := pad s) in *.
  set (initial := entry_from_bytes loc gap (regs s) (vectors s) (zf s) (byte s)).
  assert (Entry : concrete_entry loc (Z.of_nat (length raw)) gap (regs s) (vectors s) (byte s)).
  { constructor; try apply Place; try apply bytes_valid; try (intros;apply w64_range); try reflexivity.
    - exact (eq_sym (sp _ _)).
    - unfold loc,gap; rewrite sp; apply reads_any. }
  destruct (concrete_entry_representable _ _ _ _ _ (zf s) _ Entry) as [_ [_ [_ Reg]]].
  destruct (Old _ _ _ _ (zf s) _ Entry) as [_ [final [after Call]]].
  pose proof (rows _ _ _ Place) as Rows.
  destruct (RegionCore.call p abi_layout loc (policy loc gap) (mapped gap) raw (writable_byte loc gap)
    initial final after s _ _ Cert (readonly_point _ _ _ Place) Rows (fun a H=>H)
    (point_slots (fun _ _=>Unmapped) loc _ gap (fun _ _=>I) Place)
    (aligned_point p _ loc _ gap (fst initial) Place Stack eq_refl) (buffers_allow _ _ _ _)
    (one_image _ _ Load ltac:(exact (proj1 (proj2 (proj2 (proj2 (proj2 Place)))))))
    ltac:(change (rip s = w64 (rip s+0));rewrite Z.add_0_r;symmetry;apply w64_idem)
    eq_refl ltac:(intros g; apply (known_value loc _ _ (Reg (gn g))))
    ltac:(split; [intro g;apply entry_register,Reg|]; split; [intros b H;exact H|];split;[intros j z J|intro x];reflexivity) Call)
    as [k [t [Run [Back Bytes]]]].
  exists k,t. split.
  { apply (RegionAccess.checked Run),PointCore.permitted_reads;[exact Place|reflexivity|].
    now apply (readable_rows _ _ _ Place). }
 split; [exact Back|].
  eapply spec_ext; [intros;reflexivity|intros;apply (words_eq _ _ Bytes)|exact (computed_output Call)].
Qed.

Lemma region_result size : concrete_double4_contract double4_program size.
Proof.
 apply concrete_contract_from_logical;[|apply ReadFootprint.input_t_unread_correct].
 intros initial pad Entry;eapply RegionResult.with_frame.
 - eapply Logical.double4_returns_correct;exact Entry.
 - intros final Run;eapply FrameProof.double4_frame_correct;eassumption.
Qed.
