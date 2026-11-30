From ProofArithmetic Require Import Interval.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.regions.WordBounds.
From Curve25519 Require Import Field Radix51.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd Require Export FieldKernel.
From Curve25519 Require Import FieldPolynomial.
From Ed25519Simd Require Import FieldSymbolic.
From Ed25519Simd.CachedAdd Require Import Kernels.
Import ListNotations. Open Scope Z_scope.
Definition operands k r :=
 (forall i,(i<10)%nat ->0<=r i<=input_bound k i) /\
 r 28%nat=19 /\ r 29%nat=radix-1 /\
 (needs_bias k=true -> r 30%nat=bias 0 /\ r 31%nat=bias 1).
Definition right_count k := match k with PrepareAB | PrepareEH | Independent=>10%nat | PrepareFG | CarryY=>0%nat | _=>5%nat end.
Definition right_ok k := FieldKernel.bounded_rows (right_count k) (right_bound k).
Definition load_base k := match k with PrepareAB=>7%nat | PrepareEH=>9%nat | _=>8%nat end.
(* Keep conversion from evaluating the symbolic checker when unfolding the local wrapper. *)
Local Opaque code FieldKernel.check_kernel.
Theorem all_kernels_checked k : check_kernel k=true.
Proof.
 destruct k.
 - exact PrepareAB_checked.
 - exact PrepareFG_checked.
 - exact PrepareEH_checked.
 - exact Independent_checked.
 - exact Pair_checked.
 - exact Single_checked.
 - exact CarryY_checked.
Qed.
Lemma initial_models k r m : (forall i, word64 (r i)) -> operands k r ->
 forall i, models (env r m) (initial k i) (r i).
Proof.
 intros Words [Bounds [C [Mask Bias]]];apply input_register_models;try assumption.
 - intro i;destruct (Nat.ltb_spec i 10) as [Live|Other];[apply Bounds,Live|].
   unfold input_bound;rewrite (proj2 (Nat.ltb_ge i 10) Other);specialize (Words i);unfold word64 in Words;lia.
Qed.
Lemma valid_hints k r m : (forall i, word64 (r i)) -> operands k r ->
 Forall (valid_hint (env r m)) (hints k).
Proof. intros;constructor. Qed.
Lemma load_indices k : aligned_loads (code k) (load_base k) (right_count k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma loads_models k r load m : right_ok k m ->
 (forall i, (i<right_count k)%nat -> load (load_base k) (64*Z.of_nat i)=m i) ->
 forall b d, In (b,d) (loads_of(code k)) -> models (env r m) (loads k b d) (load b d).
Proof. apply (aligned_loads_model _ _ _ _ _ _ _ (load_indices k)). Qed.
Definition run_correct k := FieldKernel.run_aligned
 (all_kernels_checked k) (load_indices k) eq_refl (valid_hints k) (initial_models k).
