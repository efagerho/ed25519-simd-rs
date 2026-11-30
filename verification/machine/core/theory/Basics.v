(* Elementary facts about the core definitions: canonical reads, updates,
   the parser monad and the decoder's soundness and stability. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Encode Decode Step.
Import ListNotations.
Local Open Scope Z_scope.

Lemma read_le_ext n (left right : Z -> Z) x y :
  (forall k, 0 <= k < Z.of_nat n -> left (x+k) = right (y+k)) ->
  read_le n left x = read_le n right y.
Proof.
  revert x y. induction n as [|n IH]; intros x y Equal; [reflexivity|].
  cbn [read_le]. rewrite (IH (x+1) (y+1)).
  - specialize (Equal 0 ltac:(lia)). rewrite !Z.add_0_r in Equal. now rewrite Equal.
  - intros k K. replace (x+1+k) with (x+(1+k)) by ring.
    replace (y+1+k) with (y+(1+k)) by ring. apply Equal; lia.
Qed.

Lemma w64_range x : 0 <= w64 x < 2^64.
Proof. apply Z.mod_pos_bound; reflexivity. Qed.
Lemma w64_small x : 0 <= x < 2^64 -> w64 x = x.
Proof. apply Z.mod_small. Qed.
Lemma w64_idem x : w64 (w64 x) = w64 x.
Proof. apply w64_small, w64_range. Qed.
Lemma low64_w64 x : low64 x = w64 x.
Proof. unfold low64, w64. now rewrite Z.land_ones by lia. Qed.

Lemma madd52_parts high acc a b :
  let product := (a mod 2^52) * (b mod 2^52) in
  madd52 high acc a b = w64 (acc + if high then product / 2^52 else product mod 2^52).
Proof.
  cbv zeta. unfold madd52. rewrite low64_w64, !Z.land_ones by lia.
  destruct high; [now rewrite Z.shiftr_div_pow2 by lia|reflexivity].
Qed.

Lemma w64_madd52 high acc a b : w64 (madd52 high acc a b) = madd52 high acc a b.
Proof. rewrite madd52_parts. apply w64_idem. Qed.

Lemma reg_range s r : 0 <= reg s r < 2^64.
Proof. apply w64_range. Qed.

Lemma gpr_eqb_eq a b : gpr_eqb a b = true <-> a = b.
Proof. split; [destruct a, b; cbv; congruence|intros ->; destruct b; reflexivity]. Qed.

Lemma reg_set_reg s r v x : reg (set_reg s r v) x = if gpr_eqb x r then w64 v else reg s x.
Proof. unfold reg, set_reg; cbn [gprs]; now destruct (gpr_eqb x r). Qed.
Lemma lane_set_vec s z v x j : lane (set_vec s z v) x j = if Nat.eqb x z then w64 (v j) else lane s x j.
Proof. unfold lane, set_vec; cbn [vecs]; now destruct (Nat.eqb x z). Qed.
Lemma kbit_set_mask s k v x j :
  kbit (set_mask s k v) x j = if Nat.eqb x k then (j <? 64)%nat && v j else kbit s x j.
Proof. unfold kbit, set_mask; cbn [kmasks]; now destruct (Nat.eqb x k). Qed.

Lemma permitted_open a n : permitted open a n = true.
Proof. unfold permitted; induction (seq 0 n); cbn; auto. Qed.
Lemma store_open s a n p :
  store open s a n p = Some (with_mem s (write_mem (mem s) a (Z.of_nat n) p)).
Proof. unfold store; now rewrite permitted_open. Qed.

(* The parser monad. *)
Lemma parse_bind {A B} (p : ptree A) (f : A -> ptree B) : forall bs,
  parse (bind p f) bs =
  match parse p bs with Some (a, rest) => parse (f a) rest | None => None end.
Proof.
  induction p as [a| |k IH]; intro bs; cbn [bind parse]; try reflexivity.
  destruct bs as [|b rest]; [reflexivity|apply IH].
Qed.

(* A parser never looks past what it consumes. *)
Lemma parse_app {A} (p : ptree A) : forall bs a rest tl,
  parse p bs = Some (a, rest) -> parse p (bs ++ tl) = Some (a, rest ++ tl).
Proof.
  induction p as [x| |k IH]; intros bs a rest tl H; cbn [parse] in *.
  - now injection H as <- <-.
  - discriminate.
  - destruct bs as [|b more]; [discriminate|cbn [app]; now apply IH].
Qed.

Lemma prefix_eqb_spec xs : forall ys, prefix_eqb xs ys = true <-> firstn (length xs) ys = xs.
Proof.
  induction xs as [|x xs IH]; intros ys; cbn [prefix_eqb length firstn]; [tauto|].
  destruct ys as [|y ys]; [split; discriminate|].
  rewrite andb_true_iff, Z.eqb_eq, IH. split; [intros [-> ->]; reflexivity|intro H; now injection H].
Qed.
Lemma prefix_eqb_app xs ys tl : prefix_eqb xs ys = true -> prefix_eqb xs (ys ++ tl) = true.
Proof.
  revert ys; induction xs as [|x xs IH]; intros ys H; [reflexivity|].
  destruct ys as [|y ys]; [discriminate|]. cbn [prefix_eqb app] in *.
  apply andb_true_iff in H as [E P]. now rewrite E, IH.
Qed.
Lemma prefix_eqb_self xs tl : prefix_eqb xs (xs ++ tl) = true.
Proof. induction xs; cbn; [reflexivity|now rewrite Z.eqb_refl]. Qed.

(* An accepted instruction is valid and its encoding is what was read. *)
Theorem decode_sound bs n i : decode bs = Some (n, i) ->
  valid i = true /\ n = length (encode i) /\ firstn n bs = encode i.
Proof.
  unfold decode. destruct (parse candidate bs) as [[c rest]|]; [|discriminate].
  destruct (valid c) eqn:V; [|discriminate]. cbn [andb].
  destruct (prefix_eqb (encode c) bs) eqn:P; [|discriminate].
  intro H; injection H as <- <-. split; [exact V|split; [reflexivity|now apply prefix_eqb_spec]].
Qed.

(* Bytes after the instruction do not affect the result. *)
Theorem decode_app bs tl r : decode bs = Some r -> decode (bs ++ tl) = Some r.
Proof.
  unfold decode. destruct (parse candidate bs) as [[c rest]|] eqn:C; [|discriminate].
  rewrite (parse_app _ _ _ _ tl C).
  destruct (valid c); [|discriminate]. cbn [andb].
  destruct (prefix_eqb (encode c) bs) eqn:P; [|discriminate].
  now rewrite (prefix_eqb_app _ _ tl P).
Qed.

(* Any step permitted by a policy is a step of the unchecked machine. *)
Lemma store_erase pol s a n p t : store pol s a n p = Some t -> store open s a n p = Some t.
Proof. unfold store; destruct (permitted pol a n); [|discriminate]. now rewrite permitted_open. Qed.

(* The displacement an assembler chooses is valid and denotes the offset. *)
Lemma disp_value_for n g d : 0 < n -> disp_value n (Encode.disp_for n g d) = d.
Proof.
  intro N. unfold Encode.disp_for.
  destruct ((d =? 0) && negb (lo3 (gpr_num g) =? 5)) eqn:Z0.
  - apply andb_true_iff in Z0 as [D _]. apply Z.eqb_eq in D. now subst.
  - destruct ((d mod n =? 0) && fits_signed 8 (d / n)) eqn:S; cbn [disp_value]; [|reflexivity].
    apply andb_true_iff in S as [M _]. apply Z.eqb_eq in M.
    pose proof (Z.div_mod d n ltac:(lia)). lia.
Qed.
Lemma valid_disp_for n g d : fits_signed 32 d = true -> valid_disp g (Encode.disp_for n g d) = true.
Proof.
  intro F. unfold Encode.disp_for.
  destruct ((d =? 0) && negb (lo3 (gpr_num g) =? 5)) eqn:Z0.
  - apply andb_true_iff in Z0 as [_ B]. exact B.
  - destruct ((d mod n =? 0) && fits_signed 8 (d / n)) eqn:S; [|exact F].
    apply andb_true_iff in S as [_ B]. exact B.
Qed.
