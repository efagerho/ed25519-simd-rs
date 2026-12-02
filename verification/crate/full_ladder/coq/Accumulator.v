(* What the accumulator words represent after the seed, the doubling and
   each cached addition. *)
From Ed25519Simd Require Import PointResults.
From Coq Require Import List ZArith Lia.
From Curve25519 Require Import Radix51 Edwards group.Affine group.Representation.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.FullLadder Require Seed.
Local Open Scope Z_scope.

Definition buffer := nat->Z.
Definition zero_t (w:buffer) := forall i j,(i<5)%nat -> (j<8)%nat -> cell w (15+i)%nat j=0.
Definition seeded_xyz (w:buffer) (q:nat->point) :=
 forall j,(j<8)%nat -> represents_xyz (point_values w j) (q j).
Definition extended full (w:buffer) (q:nat->point) :=
 forall j,(j<8)%nat -> represents_point full (point_values w j) (q j).
Lemma self_value w : has_value w (point_values w).
Proof. intros j J c C;reflexivity. Qed.

Lemma seed_cache f row : (forall i,(i<20)%nat -> f i=row i) -> Seed.cache f=scalar_cache false row.
Proof.
 intro H;unfold Seed.cache,scalar_cache,cache_from_fields;f_equal;
 try match goal with |-Some _=Some _ => f_equal end;apply limbs_ext;intros i I;apply H;lia.
Qed.

(* The seed rows of lane [j] are the twenty outputs of [Seed.execute]. *)
Lemma seed_rows (w:buffer) input initial (q:nat->point) :
 (forall i j,(i<20)%nat -> (j<8)%nat -> cell w i j=Seed.out (Seed.execute (input j) (initial j)) i) ->
 (forall j,(j<8)%nat -> Seed.bounded (input j)) ->
 (forall j,(j<8)%nat -> represents_cache (Seed.cache (input j)) (q j)) ->
 loose_xyz w /\ seeded_xyz w q /\ zero_t w.
Proof.
 intros Row Bound Cache;split;[|split].
 - intros c j C J;eapply loose_ext;[|apply (Seed.seed_bound _ c (Bound j J))].
   intros i I;symmetry;rewrite Row by lia;apply Seed.routed;assumption.
 - intros j J;assert (E:point_values w j=Seed.output_point (input j) (initial j)).
   { unfold point_values,point_from_fields,word_coordinate,field_at,Seed.output_point;f_equal;
     apply limbs_ext;intros i I;apply Row;lia. }
   rewrite E;apply Seed.seed_represents;[apply Bound,J|apply Cache,J].
 - intros i j I J;rewrite Row by lia;apply Seed.zero_t,I.
Qed.

Lemma first_double defer w v q : double_spec defer w v -> loose_xyz w -> seeded_xyz w q ->
 point_bounds defer v /\ extended true v (fun j=>multiple 16 (q j)).
Proof.
 intros D W Q;destruct(double_values _ _ _ _ (self_value w) W D) as [B V].
 split;[exact B|intros j J;eapply represents_equivalent;[exact(V j J)|apply double_four_represents,Q,J]].
Qed.
Lemma point_add defer f a w t v q u :
 addition_spec defer f a w t v -> cached_point_bounds w -> cache_bounds a t ->
 extended true w q -> (forall j,(j<8)%nat -> represents_cache (cache_values a t j) (u j)) ->
 point_bounds defer v /\ extended f v (fun j=>plus (q j) (u j)).
Proof.
 intros Add W B Q U;destruct(add_values _ f a _ _ _ _ (self_value w) W B Add) as [R V];split;[exact R|].
 intros j J;eapply represents_equivalent;[exact(V j J)|apply add_represents;auto].
Qed.
