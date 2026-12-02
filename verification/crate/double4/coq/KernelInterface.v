From ProofArithmetic Require Import Interval.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.regions.WordBounds.
From Curve25519 Require Import Field Radix51.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd Require Export FieldKernel.
From Curve25519 Require Import FieldPolynomial.
From Ed25519Simd Require Import FieldSymbolic.
From Ed25519Simd.Double4 Require Import Kernels.
Import ListNotations. Open Scope Z_scope.
Definition operands k r :=
 (forall i, (i<10)%nat -> 0<=r i<=input_bound k i) /\
 (match k with SquarePair=>r 1%nat+r 0%nat/radix<split /\ r 6%nat+r 5%nat/radix<split | _=>True end) /\
 r 28%nat=19 /\ r 29%nat=radix-1 /\
 (match k with SubtractReduce=>r 30%nat=bias 0 /\ r 31%nat=bias 1 | _=>True end).
Definition right_count k := match k with AddReduce | SquarePair=>0%nat | SubtractReduce=>10%nat | _=>5%nat end.
Definition right_ok k := FieldKernel.bounded_rows (right_count k) (right_bound k).
Definition load_base k := match k with SubtractReduce=>6%nat | _=>8%nat end.
(* Keep conversion from evaluating the symbolic checker when unfolding the local wrapper. *)
Local Opaque code FieldKernel.check_kernel.
Theorem all_kernels_checked k : check_kernel k=true.
Proof. destruct k; [exact add_reduce_checked | exact square_pair_checked | exact subtract_reduce_checked | exact multiply_pair_checked | exact multiply_single_checked]. Qed.
Lemma initial_models k r m : (forall i, word64 (r i)) -> operands k r ->
 forall i, models (env r m) (initial k i) (r i).
Proof.
 intros Words [Bounds [_ [C [Mask Bias]]]];apply input_register_models;try assumption.
 - intro i;destruct (Nat.ltb_spec i 10) as [Live|Other];[apply Bounds,Live|].
   unfold input_bound;rewrite (proj2 (Nat.ltb_ge i 10) Other);specialize (Words i);unfold word64 in Words;lia.
 - destruct k;cbn [needs_bias];intros;try discriminate;exact Bias.
Qed.
Lemma valid_hints k r m : (forall i, word64 (r i)) -> operands k r ->
 Forall (valid_hint (env r m)) (hints k).
Proof.
 intros W [B [H _]]. destruct k;cbn [hints];try solve [constructor].
 destruct H as [X Y]. apply Forall_forall; intros h Member.
 cbn [map] in Member; destruct Member as [<- | [<- | []]]; unfold valid_hint;
 cbn [lower upper term val regvar env ProofArithmetic.Interval.I enclosure lower_bound upper_bound];
 pose proof (W 0%nat);pose proof (W 1%nat);pose proof (W 5%nat);pose proof (W 6%nat);
 unfold word64 in *;
 pose proof (Z.div_pos (r 0%nat) radix ltac:(lia) ltac:(unfold radix;lia));
 pose proof (Z.div_pos (r 5%nat) radix ltac:(lia) ltac:(unfold radix;lia));
 first [change (0<=r 1%nat+r 0%nat/radix<=split-1) | change (0<=r 6%nat+r 5%nat/radix<=split-1)];lia.
Qed.
Lemma load_indices k : aligned_loads (code k) (load_base k) (right_count k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Definition run_correct k := FieldKernel.run_aligned
 (all_kernels_checked k) (load_indices k) eq_refl (valid_hints k) (initial_models k).
