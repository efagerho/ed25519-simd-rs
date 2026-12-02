(* The reducer's public ABI and canonical residue on flat core memory. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.RegionResult.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program Images.
From Machine Require Import sym.regions.Transfers sym.regions.Buffers sym.regions.Operations sym.regions.RegionRun sym.regions.RegionCore.
From Ed25519Simd.Scalar Require Import Program ScalarABI ScalarMemory ScalarSpec ScalarBytes.
From Ed25519Simd.Scalar Require Import Audit.
From Ed25519Simd.Scalar Require Logical FrameProof.
Import ListNotations. Local Open Scope Z_scope.
Local Notation gn g := (Z.to_nat (gpr_num g)) (only parsing).

Lemma mapped_row a writing : vector_ok abi_layout a writing=true -> mapped (VectorCell a).
Proof.
  destruct a as [r d]. unfold vector_ok,access,abi_layout,mapped,vector_in;cbn [fst snd].
  rewrite andb_true_iff,Z.eqb_eq. intros [M Ok].
  destruct ((r =? stack)%nat && (d/64 =? 0)); [discriminate|].
  pose proof (Z.div_mod d 64 ltac:(lia)). destruct ((r =? output)%nat && _ && _) eqn:O.
  - repeat rewrite andb_true_iff in O. destruct O as [[R A] B];apply Nat.eqb_eq in R;apply Z.leb_le in A;apply Z.ltb_lt in B.
    left;auto;repeat split;congruence || lia.
  - destruct ((r =? input)%nat && _ && _) eqn:I; [|discriminate].
    repeat rewrite andb_true_iff in I. destruct I as [[R A] B];apply Nat.eqb_eq in R;apply Z.leb_le in A;apply Z.ltb_lt in B.
    right;repeat split;congruence || lia.
Qed.

Lemma slot loc size : valid_placement loc size -> forall a, return_ok abi_layout a=true ->
  w64 (address_of loc a)=address_of loc a.
Proof.
  intros [_ [_ [Frame _]]] [r d]. unfold return_ok,access,abi_layout;cbn [fst snd].
  rewrite andb_true_iff,Z.eqb_eq. intros [M Ok]. destruct ((r =? stack)%nat && (d/64 =? 0)) eqn:S.
  2: { repeat match type of Ok with context [if ?b then _ else _] => destruct b end;discriminate. }
  apply andb_true_iff in S as [R D];apply Nat.eqb_eq in R;apply Z.eqb_eq in D;subst r.
  change (Z.testbit (2^0) ((d/8) mod 8)=true) in Ok. rewrite Z.pow2_bits_eqb in Ok by lia. apply Z.eqb_eq in Ok.
  pose proof (Z.div_mod (d/8) 8 ltac:(lia)) as Q. rewrite Z.div_div in Q by lia. change (8*8) with 64 in Q.
  pose proof (Z.div_mod d 8 ltac:(lia)). apply w64_small; unfold address_of,fits64 in *;cbn [fst snd];lia.
Qed.

(* The reducer's caller can also rely on the preservation of volatile
   registers other than RAX. Check their symbolic values on the actual path. *)
Lemma kept incoming d final : returns scalar_program abi_layout (initial_control incoming,d) final ->
  forall g, g<>RAX -> g<>RSP -> Blocks.gpr (fst final) (gn g)=Blocks.gpr (initial_control incoming) (gn g).
Proof.
  intro Ret.
  set (result := path 100 scalar_program abi_layout (initial_control incoming)).
  assert (Keep : forall g, g<>RAX -> g<>RSP -> option_map (fun r => Blocks.gpr (fst r) (gn g)) result =
    Some (Blocks.gpr (initial_control incoming) (gn g))).
  { intros g A SP. destruct g;try contradiction;vm_compute;reflexivity. }
  destruct result as [[c es]|] eqn:E.
  - assert (Path : path 100 scalar_program abi_layout (initial_control incoming)=Some(c,es)) by exact E.
    pose proof (return_unique _ _ _ _ _ Ret (path_returns _ _ _ _ _ _ Path d)) as ->.
    intros g A SP. specialize (Keep g A SP). now injection Keep.
  - discriminate (Keep RCX ltac:(discriminate) ltac:(discriminate)).
Qed.

Theorem certified raw : certificate scalar_program raw ->
  forallb no_align (sites scalar_program) = true ->
  concrete_scalar_contract scalar_program (Z.of_nat (length raw)) -> call raw.
Proof.
  intros Cert Al Old s Load Place. set (loc:=layout s) in *. set (initial:=entry_from_bytes loc (regs s) (vectors s) (zf s) (byte s)).
  assert (Entry : concrete_entry loc (Z.of_nat (length raw)) (regs s) (vectors s) (byte s)).
  { constructor;try apply Place;try apply bytes_valid;try (intros;apply w64_range);try reflexivity. }
  destruct (concrete_entry_representable _ _ _ _ (zf s) _ Entry) as [_ [_ [_ Reg]]].
  assert (M : matches loc (fst initial) (snd initial) (byte s) s).
  { split;[intro g;apply entry_register,Reg|]. split;[intros b H;exact H|]. split;[intros j z J|intro x];reflexivity. }
  destruct (Old _ _ _ (zf s) _ Entry) as [final [after Call]].
  assert (Out : readonly (code_base loc) [(0,raw)] (policy loc)).
  { intros a bs [Eq|[]] j J. injection Eq as <- <-. apply not_true_is_false. change (between (origin loc output) (origin loc output+320) (code_base loc + 0 + Z.of_nat j)=true -> False).
    rewrite between_spec. destruct Place as (_&_&_&_&_&_&_&_&_&D&_). unfold disjoint in D. lia. }
  assert (Rows : addresses loc abi_layout).
  { intros [r d] w W. destruct (mapped_row _ _ W) as [V|V];unfold vector_in in V;cbn [fst snd] in V;
    destruct Place as [O [I _]];destruct V as [-> [Lo [Hi _]]]; apply w64_small;unfold address_of,fits64 in *;cbn [fst snd];lia. }
  destruct (byte_run_with_access scalar_program abi_layout loc (policy loc) mapped raw Cert Out Rows (fun a=>mapped_row a false)
    (slot _ _ Place) initial final (byte s) after s _ (did_return Call) (byte_guarantee Call)
    (fun fuel=>align_free _ Al loc _ fuel _)
    (fun x H=>proj2 (between_spec _ _ _) H)
    (one_image _ _ Load ltac:(exact (proj1 (proj2 (proj2 (proj2 (proj2 Place)))))))
    ltac:(change (rip s = w64 (rip s+0));rewrite Z.add_0_r;symmetry;apply w64_idem) M) as [k [t [Run [Back [_ Final]]]]].
  pose proof (returned_registers loc initial final (byte s) after s t (restored_stack Call) (RegionResult.saved_registers Call)
    (fun g=>known_value loc _ _ (Reg (gn g))) M Final Back eq_refl) as [PC [SP _]].
  assert (Guard:RegionAccess.covers loc abi_layout raw (RegionAccess.pop_region loc (fst initial) (writable_byte loc)) (permissions loc raw)).
  { destruct Place as [OutFit [InFit [StackFit _]]];apply RegionAccess.covers_initial.
    - intros a Good;destruct (mapped_row a false Good) as [O|I].
      + eapply RegionAccess.vector_region;[|exact OutFit|exact O];cbn [regions In];tauto.
      + eapply RegionAccess.vector_region;[|exact InFit|exact I];cbn [regions In];tauto.
    - apply (RegionAccess.single_return _ _ caller_slot).
      eapply RegionAccess.span_region with (base:=origin loc stack) (size:=8);
        [cbn [regions In];tauto|exact (proj1 StackFit)|exact (proj2 StackFit)| |];
        change (address_of loc caller_slot) with (origin loc stack+0);lia.
    - intros x X;unfold writable_byte in X;split;[unfold fits64 in OutFit;lia|].
      eapply RegionAccess.byte_region;[|exact X];cbn [regions In];tauto. }
  exists k,t. split;[exact (RegionAccess.checked Run _ Guard)|]. split;[exact PC|]. split;[exact SP|]. split.
  - intros g A St. destruct Final as [G _]. specialize (G g).
    pose proof (kept _ _ _ (did_return Call) g A St) as K. change (Blocks.gpr (fst final) (gn g)=Blocks.gpr (fst initial) (gn g)) in K.
    change (represents loc (Blocks.gpr (fst final) (gn g)) (reg t g)) in G.
    rewrite K in G. specialize (Reg (gn g)). change (FlatMemory.resolve_scalar loc (Blocks.gpr (fst initial) (gn g))=Some (regs s (gn g))) in Reg.
    pose proof (reg_at s g) as At;change (regs s (gn g)=reg s g) in At;rewrite At in Reg.
    destruct (Blocks.gpr (fst initial) (gn g));cbn [represents FlatMemory.resolve_scalar] in *; try discriminate;
      injection Reg as Eq;rewrite Eq in G;now rewrite w64_small in G by apply w64_range.
  - destruct Final as [_ [_ [_ Bytes]]]. intros j J. destruct (computed_output Call j J) as [Value Bounds].
    split;[|intros i I;rewrite (words_eq _ _ Bytes);apply Bounds,I].
    etransitivity;[|exact Value]. unfold lane_output. f_equal. apply map_ext;intro i;apply (words_eq _ _ Bytes).
Qed.

Lemma region_result size : concrete_scalar_contract scalar_program size.
Proof.
 apply concrete_contract_from_logical.
 intros initial Entry;eapply RegionResult.with_frame.
 - eapply Logical.scalar_returns_correct;exact Entry.
 - intros final Run;eapply FrameProof.scalar_frame_correct;eassumption.
Qed.
