From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
From Curve25519 Require Import Torsion group.Cofactor.
From Machine Require Import sym.masks.MaskTrace sym.masks.LowerVector.
From Machine.core Require State Step.
From Machine Require Import sym.masks.MaskPrograms.
From Machine.sym Require Walk Wires WalkSound.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.field51 Require Import RootMasks.
From Ed25519Simd.Torsion Require Import Program Schedule Audit Lane ObjectBytes.
Local Open Scope Z_scope.

(* A successful all-lanes comparison returns the comparison mask itself.
   Every other mask selects the complete per-lane test. *)
Local Lemma select_mask (quick full:nat->Z) (P:nat->Prop) :
 (forall j,(j<8)%nat -> (quick j=0 \/ quick j=1) /\ (quick j=1 -> P j)) ->
 (forall j,(j<8)%nat -> bit_spec (full j) (P j)) ->
 let mask:=if mask_word 8 quick =? 255 then mask_word 8 quick else mask_word 8 full in
 0<=mask<256 /\ forall j,(j<8)%nat -> (Z.testbit mask (Z.of_nat j)=true <-> P j).
Proof.
 intros Q F. destruct (Z.eqb_spec (mask_word 8 quick) 255) as [All|Miss].
 - rewrite All. split; [lia|]. intros j J.
   destruct (mask_word_bits 8 quick (fun j H=>proj1(Q j H))) as [_ Bits].
   rewrite All in Bits. split;[intro B;exact(proj2(Q j J)(proj1(Bits j J) B))|].
   intros _. change 255 with (Z.ones 8). apply Z.ones_spec_low;lia.
 - destruct (mask_word_bits 8 full (fun j H=>proj1(F j H))) as [Range Bits].
   split;[exact Range|]. intros j J;rewrite Bits by assumption;exact(proj2(F j J)).
Qed.

Local Lemma branch_result t a x b y inputs ini :
 t = Branch a x 255 (Exit a x Datatypes.tt) (Exit b y Datatypes.tt) ->
 result t inputs ini = Some (if mask_value a x inputs ini =? 255 then
     mask_value a x inputs ini else mask_value b y inputs ini).
Proof. intros ->;cbn [result];destruct (mask_value a x inputs ini =? 255);reflexivity. Qed.

Local Lemma full_meaning mask q r :
 (0 <= mask < 256 /\ forall j, (j < 8)%nat ->
   (Z.testbit mask (Z.of_nat j) = true <-> torsion_check (q j) (r j))) ->
 0 <= mask < 256 /\ forall j, (j < 8)%nat -> lane_result mask j (q j) (r j).
Proof.
 intros [Range Bits]. split; [exact Range|]. intros j J. specialize (Bits j J).
 split; [exact Bits|]. intros P R Q A AffineR.
 rewrite Bits. exact (torsion_check_correct _ _ P R Q A AffineR).
Qed.

Local Opaque result short long.
Local Lemma run_ok pad p r ini : (pad < 4)%nat -> input_bounds p r ->
 exists mask,
   result (program_tree 1500 1032 20 code pad) (inputs p r) ini = Some mask /\
   0 <= mask < 256 /\
   forall j, (j < 8)%nat -> lane_result mask j (point_values p j) (point_values r j).
Proof.
 intros Pad Bounds. rewrite (branch_result _ _ _ _ _ _ _ (paths_checked pad Pad)).
 eexists;split;[reflexivity|].
 apply full_meaning, select_mask.
 - intros j J. destruct (early_lane p r ini j J Bounds) as [Bit Det].
   split;[exact Bit|]. intro B. apply determinant_zero_accepts, Det, B.
 - intros j J;apply full_lane;assumption.
Qed.

(* The routine reads only the rows of P and R it uses. *)
Local Lemma reads_used pad : (pad < 4)%nat ->
 Wires.trace_reads input_used (program_tree 1500 1032 20 code pad) = true.
Proof. intro Pad. rewrite (paths_checked pad Pad). vm_compute. reflexivity. Qed.

Local Lemma core_ok s0 slide pad :
 WalkSound.placed s0 slide [(0, symbol_bytes)] (fun _ => 20%nat) pad 1032 0 ->
 input_bounds (core_rows s0 State.RDI) (core_rows s0 State.RSI) ->
 exists k c mask,
   WalkSound.Guard.run (WalkSound.permissions s0 slide [(0, symbol_bytes)] (fun _ => 20%nat) 1032)
        (WalkSound.pol s0 1032) k s0 = Some c /\ WalkSound.returned s0 1032 c mask /\
   0 <= mask < 256 /\
   forall j, (j < 8)%nat -> lane_result mask j (point_values (core_rows s0 State.RDI) j)
                             (point_values (core_rows s0 State.RSI) j).
Proof.
 intros Pl Bounds. pose proof (WalkSound.placed_pad _ _ _ _ _ _ _ Pl) as Pad.
 destruct (run_ok pad _ _ (WalkSound.ini s0) Pad Bounds) as [mask [Run Facts]].
 destruct (WalkSound.placed_rows _ _ _ _ _ _ _ Pl State.RDI (or_intror eq_refl)) as [FitP _].
 destruct (WalkSound.placed_rows _ _ _ _ _ _ _ Pl State.RSI (or_introl eq_refl)) as [FitR _].
 replace symbol_bytes with (bytes code) in Pl |- * by (vm_compute; reflexivity).
 assert (Raw : result (Walk.routine 1500 1032 (fun _ => 20%nat) pad [(0, bytes code)] 0)
                 (WalkSound.inp s0) (WalkSound.ini s0) = Some mask).
 { rewrite <- program_writes_routine, <- erase_result, <- program_tree_writes.
   rewrite (Wires.result_inputs input_used _ _ (inputs (core_rows s0 State.RDI) (core_rows s0 State.RSI)));
     [exact Run|now apply reads_used|].
   intros j b i U. unfold input_used in U. apply andb_true_iff in U as [Bb I].
   apply Nat.ltb_lt in I. cbv beta in FitP, FitR.
   apply orb_true_iff in Bb as [B7|B6].
   - apply Nat.eqb_eq in B7. subst b.
     rewrite WalkSound.inp_row by (change (Instructions.gpr_nat 7) with State.RDI; lia). reflexivity.
   - apply andb_true_iff in B6 as [B6 _]. apply Nat.eqb_eq in B6. subst b.
     rewrite WalkSound.inp_row by (change (Instructions.gpr_nat 6) with State.RSI; lia). reflexivity. }
 destruct (WalkSound.placed_return _ _ _ _ _ _ _ _ _ Pl Raw) as [k [c [R Ret]]].
 exists k, c, mask. split; [exact R|split; [exact Ret|exact Facts]].
Qed.

Theorem component_checks : circuit_facts.
Proof.
 constructor;[|exact run_ok].
 intros pad P input initial;apply all_branch_writes;destruct pad as [|[|[|[|pad]]]];try lia;vm_compute;reflexivity.
Qed.

Theorem assembled_torsion_correct : torsion_contract symbol_bytes.
Proof.
 constructor;[vm_compute;reflexivity|vm_compute;reflexivity|exact core_ok].
Qed.
