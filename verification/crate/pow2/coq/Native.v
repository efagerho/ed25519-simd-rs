(* The paired exponentiation ABI on flat core memory. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.regions.RegionResult sym.regions.FlatMemory sym.regions.ByteMemory.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Program Images.
From Machine Require Import sym.regions.Buffers sym.regions.Transfers sym.regions.Operations sym.regions.RegionRun sym.regions.RegionCore.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Pow2 Require Import Pow2ABI Pow2Memory Pow2Bytes Pow2Spec.
From Ed25519Simd.Pow2 Require FrameProof.
From Ed25519Simd.Pow2 Require Import Program Audit.
From Ed25519Simd.Pow2 Require Execution.
Import ListNotations. Local Open Scope Z_scope.
Local Notation gn g := (Z.to_nat (gpr_num g)) (only parsing).

Lemma rows loc size : valid_placement loc size -> addresses loc abi_layout.
Proof.
  intros [A [B [O [St _]]]] a w Perm. pose proof (FrameProof.mapped_vector a (vector_readable _ _ _ Perm)) as M.
  apply w64_small. destruct a as [r d]; unfold vector_in in M; cbn [fst snd] in M.
  unfold address_of, fits64,entry_rsp in *; cbn [fst snd]. destruct M as [M|[M|[M|M]]];
    destruct M as [-> [Lo [Hi _]]]; lia.
Qed.

Lemma slots loc size : valid_placement loc size -> forall a, return_ok abi_layout a=true ->
  w64 (address_of loc a)=address_of loc a.
Proof.
  intros [_ [_ [_ [St _]]]] [r d]. unfold return_ok,access,abi_layout; cbn [fst snd].
  rewrite andb_true_iff,Z.eqb_eq. intros [Al P].
  destruct (r =? stack)%nat eqn:R.
  - apply Nat.eqb_eq in R. subst r. destruct ((0 <=? d/64) && (d/64 <? 30)); [discriminate|].
    destruct (d/64 =? -1) eqn:Neg.
    + apply Z.eqb_eq in Neg. change (Z.testbit (2^7) (d/8 mod 8)=true) in P.
      rewrite Z.pow2_bits_eqb in P by lia. apply Z.eqb_eq in P.
      pose proof (Z.div_mod d 8 ltac:(lia)) as D. pose proof (Z.div_mod (d/8) 8 ltac:(lia)) as Q. rewrite Z.div_div in Q by lia. change (8*8) with 64 in Q.
      apply w64_small. unfold address_of,entry_rsp,fits64 in *;cbn [fst snd]. lia.
    + destruct (d/64 =? 30) eqn:Top; [|discriminate]. apply Z.eqb_eq in Top.
      change (Z.testbit (2^1) (d/8 mod 8)=true) in P. rewrite Z.pow2_bits_eqb in P by lia. apply Z.eqb_eq in P.
      pose proof (Z.div_mod d 8 ltac:(lia)) as D. pose proof (Z.div_mod (d/8) 8 ltac:(lia)) as Q. rewrite Z.div_div in Q by lia. change (8*8) with 64 in Q.
      apply w64_small. unfold address_of,entry_rsp,fits64 in *;cbn [fst snd]. lia.
  - destruct (r =? output)%nat; repeat match type of P with context [if ?b then _ else _] => destruct b end;discriminate.
Qed.

(* The top-level call and callers inside a larger program share this ABI.
   Only the original return word and slots written by a push can be popped. *)
Lemma permitted_reads loc size raw c : valid_placement loc size ->
 (forall a, return_memory c a=if ptr_eq a caller_slot then Some Caller else None) ->
 RegionAccess.covers loc abi_layout raw (RegionAccess.pop_region loc c (writable_byte loc)) (permissions loc raw).
Proof.
 intros [A [B [O [St _]]]] Incoming.
 apply RegionAccess.covers_initial.
 - intros a Good;destruct (FrameProof.mapped_vector a Good) as [Stack|[Output|[IA|IB]]].
   + destruct a as [r d];destruct Stack as [R [L [H _]]];cbn [fst snd] in *;subst r.
     eapply RegionAccess.span_region with (base:=entry_rsp loc-1936) (size:=1944);
       [cbn [regions In];tauto|exact (proj1 St)|exact (proj2 St)| |];
       unfold entry_rsp,address_of;cbn [fst snd Z.of_nat];lia.
   + eapply RegionAccess.vector_region;[|exact O|exact Output];cbn [regions In];tauto.
   + eapply RegionAccess.vector_region;[|exact A|exact IA];cbn [regions In];tauto.
   + eapply RegionAccess.vector_region;[|exact B|exact IB];cbn [regions In];tauto.
 - intros a v; rewrite Incoming;apply (RegionAccess.single_return _ _ caller_slot).
   eapply RegionAccess.span_region with (base:=entry_rsp loc-1936) (size:=1944);
     [cbn [regions In];tauto|exact (proj1 St)|exact (proj2 St)| |];
     change (address_of loc caller_slot) with (entry_rsp loc);lia.
 - intros x [Dest|Stack];unfold fits64 in *;split;try lia.
   + eapply RegionAccess.byte_region;[|exact Dest];cbn [regions In];tauto.
   + eapply RegionAccess.byte_region with (base:=entry_rsp loc-1936) (size:=1944);
       [cbn [regions In];tauto|lia].
Qed.

Theorem certified p raw : certificate p raw -> forallb no_align (sites p)=true ->
  concrete_pow2_contract p (Z.of_nat (length raw)) -> call raw.
Proof.
  intros Cert No Old s Load Place. set (loc := placement s) in *.
  set (before := byte s). set (initial := entry_from_bytes loc (regs s) (vectors s) (zf s) before).
  assert (SP : entry_rsp loc = reg s RSP) by (unfold entry_rsp,loc,placement; cbn [origin stack];ring).
  assert (Entry : concrete_entry loc (Z.of_nat (length raw)) (regs s) (vectors s) before).
  { constructor; try apply Place; try apply bytes_valid; try (intros;apply w64_range); try reflexivity.
    - exact (eq_sym SP).
    - rewrite SP. apply reads_any. }
  destruct (concrete_entry_representable _ _ _ _ (zf s) _ Entry) as [_ [_ [_ Reg]]].
  assert (M : matches loc (fst initial) (snd initial) before s).
  { split; [intros g;apply entry_register, Reg|]. split; [intros b H;exact H|]. split; [intros j z J|intro x];reflexivity. }
  destruct (Old _ _ _ (zf s) _ Entry) as [final [after Call]].
  assert (Out : readonly (code_base loc) [(0,raw)] (policy loc)).
  { destruct Place as (_&_&_&_&_&_&_&_&_&_&_&_&_&D&S).
    apply buffers_readonly; unfold disjoint,entry_rsp in *; lia. }
  assert (Im : images_ok (code_base loc) [(0,raw)] s).
  { apply one_image; [exact Load|exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Place))))))]. }
  destruct (RegionCore.call p abi_layout loc (policy loc) mapped raw (writable_byte loc)
    initial final after s _ _ Cert Out (rows _ _ Place) (fun a H=>H) (slots _ _ Place)
    (fun fuel=>align_free _ No loc _ fuel _) (buffers_allow _ _ _ _) Im
    ltac:(change (rip s = w64 (rip s+0));rewrite Z.add_0_r;symmetry;apply w64_idem)
    eq_refl (fun g=>known_value loc _ _ (Reg (gn g))) M Call) as [k [t [Run [Back Bytes]]]].
  exists k,t. split.
  { apply (RegionAccess.checked Run),permitted_reads with (size:=Z.of_nat(length raw));[exact Place|reflexivity]. }
 split; [exact Back|]. pose proof (computed_output Call) as S.
    intros Bound mode j J. specialize (S Bound mode j J). destruct S as [Limbs Value]. split.
    + intros i I. unfold cell. rewrite (words_eq _ _ Bytes). apply Limbs,I.
    + erewrite field_at_ext; [exact Value|intros k' K; apply (words_eq _ _ Bytes)|destruct mode;lia|exact J].
Qed.

Lemma region_result size : concrete_pow2_contract pow2_program size.
Proof.
 apply concrete_contract_from_logical.
 intros initial a b Entry;eapply RegionResult.with_frame.
 - eapply Execution.pow2_returns_correct;exact Entry.
 - intros final Run;eapply FrameProof.pow2_frame_correct;eassumption.
Qed.
