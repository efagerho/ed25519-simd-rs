(* Facts every block of a live window uses on the core state it reaches:
   bytes outside the caller's writable regions keep their original values,
   so the linked symbols and the batch symbol are still loaded and no store
   of the window can reach them. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program.
From Machine.core.theory Require Permissions Symbolic.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage Audit.
Import ListNotations. Local Open Scope Z_scope.

Definition original e (s:state) := forall x,~writable e x -> byte s x=byte e x.

Lemma child_fit pol bias e a bs : LoadedImage.loaded pol bias (byte e) (writable e) -> In (a,bs) (children pol) ->
 0<=bias+a /\ bias+a+Z.of_nat(length bs)<=2^64.
Proof. intros I M;exact (proj1 (symbols _ _ _ _ I _ _ M)). Qed.
Lemma child_fixed pol bias e a bs : LoadedImage.loaded pol bias (byte e) (writable e) -> In (a,bs) (children pol) ->
 forall x,bias+a<=x<bias+a+Z.of_nat(length bs) -> ~writable e x.
Proof. intros I M x X;apply (immutable _ _ _ _ I);left;exists a,bs;split;[exact M|exact X]. Qed.
Lemma child_ro pol bias e a bs : LoadedImage.loaded pol bias (byte e) (writable e) -> In (a,bs) (children pol) ->
 forall j,(j<length bs)%nat -> State.writable (store_policy e) (bias+a+Z.of_nat j)=false.
Proof.
 intros I M j J;apply Bool.not_true_is_false;intro W;apply store_policy_spec in W.
 apply (child_fixed _ _ _ a bs I M (bias+a+Z.of_nat j));[lia|exact W].
Qed.
Lemma child_loaded pol bias e s a bs : LoadedImage.loaded pol bias (byte e) (writable e) -> original e s ->
 In (a,bs) (children pol) -> Program.loaded s (bias+a) bs.
Proof.
 intros I Keep M i J;unfold Program.loaded;rewrite Keep;[exact (proj2 (symbols _ _ _ _ I _ _ M) i J)|].
 apply (child_fixed _ _ _ a bs I M);lia.
Qed.

Lemma text_fit pol bias pc text e : caller_conditions pol bias pc text e -> 0<=bias+pc /\ bias+pc+Z.of_nat(length text)<=2^64.
Proof. intro A;exact (entry_range _ _ _ _ _ A). Qed.
Lemma text_fixed pol bias pc text e : caller_conditions pol bias pc text e -> (0<Scatter.count e)%nat ->
 forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x.
Proof. intros A L;destruct (batch_inputs _ _ _ _ _ A L) as [_ [_ [[_ Away] _]]];exact Away. Qed.
Lemma text_ro pol bias pc text e : caller_conditions pol bias pc text e -> (0<Scatter.count e)%nat ->
 forall j,(j<length text)%nat -> State.writable (store_policy e) (bias+pc+Z.of_nat j)=false.
Proof.
 intros A L j J;apply Bool.not_true_is_false;intro W;apply store_policy_spec in W.
 apply (text_fixed _ _ _ _ _ A L (bias+pc+Z.of_nat j));[lia|exact W].
Qed.
Lemma text_loaded pol bias pc text e s : caller_conditions pol bias pc text e -> (0<Scatter.count e)%nat ->
 original e s -> Program.loaded s (bias+pc) text.
Proof.
 intros A L Keep i I;unfold Program.loaded;rewrite Keep;[exact (entry_text _ _ _ _ _ A i I)|].
 apply (text_fixed _ _ _ _ _ A L);lia.
Qed.

(* A run under the caller's store policy keeps the original bytes. *)
Lemma original_after e perm n s t : original e s -> Machine.core.Access.run perm (store_policy e) n s=Some t -> original e t.
Proof.
 intros Keep Run x X;rewrite (Machine.core.theory.Symbolic.run_outside _ _ _ _ _ Run);[apply Keep,X|].
 apply Bool.not_true_is_false;intro W;apply store_policy_spec in W;exact (X W).
Qed.
