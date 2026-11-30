(* Stepping through code that is known to be in memory.

   A proof about a program states once that its bytes are loaded. Each
   instruction is then found by running the decoder on those bytes, which is
   a closed computation: nobody lists offsets, lengths or instructions by
   hand. [stepping] does this for one instruction. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics RoundTrip.
Import ListNotations.
Local Open Scope Z_scope.

(* The bytes of [text] are in memory starting at [a]. *)
Definition loaded (s : state) (a : Z) (text : list Z) : Prop :=
  State.bytes_at (byte s) a text.

Lemma window_nth s i : (i < 15)%nat -> nth i (window s) 0 = byte s (rip s + Z.of_nat i).
Proof.
  intro I. unfold window.
  rewrite (nth_indep _ 0 (byte s (rip s + Z.of_nat 0))) by (rewrite length_map, length_seq; exact I).
  rewrite (map_nth (fun j => byte s (rip s + Z.of_nat j)) (seq 0 15) 0%nat i).
  now rewrite seq_nth by exact I.
Qed.

Lemma window_length s : length (window s) = 15%nat.
Proof. reflexivity. Qed.

Lemma starts_with (xs : list Z) : forall ys, (length xs <= length ys)%nat ->
  (forall i, (i < length xs)%nat -> nth i ys 0 = nth i xs 0) ->
  ys = xs ++ skipn (length xs) ys.
Proof.
  induction xs as [|x xs IH]; intros ys L N; [reflexivity|].
  destruct ys as [|y ys]; [cbn in L; lia|]. cbn [length skipn app].
  f_equal; [exact (N 0%nat ltac:(cbn; lia))|].
  apply IH; [cbn in L; lia|]. intros i I. exact (N (S i) ltac:(cbn; lia)).
Qed.

(* The instruction the decoder finds at offset [off] of the loaded text is
   the one the machine executes when RIP points there. *)
Theorem decode_loaded s a text off n i :
  loaded s a text -> rip s = a + Z.of_nat off ->
  decode (skipn off text) = Some (n, i) -> (n <= 15)%nat ->
  decode (window s) = Some (n,i).
Proof.
  intros L P D Short. destruct (decode_sound _ _ _ D) as [V [N E]]. subst n.
  assert (Fits : (length (encode i) <= length (skipn off text))%nat).
  { rewrite <- E. rewrite length_firstn. lia. }
  rewrite length_skipn in Fits.
  assert (Win : window s = encode i ++ skipn (length (encode i)) (window s)).
  { apply starts_with; [exact Short|]. intros j J.
    rewrite window_nth by lia. rewrite P.
    replace (a + Z.of_nat off + Z.of_nat j) with (a + Z.of_nat (off + j)) by lia.
    rewrite L by lia. rewrite <- E, nth_firstn, nth_skipn.
    now replace (j <? length (encode i))%nat with true by (symmetry; apply Nat.ltb_lt; exact J). }
  now rewrite Win, (decode_encode i _ V).
Qed.

Theorem step_loaded pol s a text off n i :
  loaded s a text -> rip s = a + Z.of_nat off ->
  decode (skipn off text) = Some (n, i) -> (n <= 15)%nat ->
  step pol s = exec pol i (rip s + Z.of_nat n) s.
Proof. intros L P D Short;unfold step;now rewrite (decode_loaded _ _ _ _ _ _ L P D Short). Qed.

(* Loaded code stays loaded across a store that does not touch it. *)
Lemma loaded_store pol s t a text x n p :
  store pol s x n p = Some t -> loaded s a text ->
  (x + Z.of_nat n <= a \/ a + Z.of_nat (length text) <= x) -> loaded t a text.
Proof.
  unfold store. destruct (permitted pol x n); [|discriminate]. intro H; injection H as <-.
  intros L Apart i I. unfold byte. cbn [mem with_mem]. unfold write_mem.
  replace ((x <=? a + Z.of_nat i) && (a + Z.of_nat i <? x + Z.of_nat n)) with false; [exact (L i I)|].
  symmetry. apply andb_false_iff. destruct Apart; [right; apply Z.ltb_ge|left; apply Z.leb_gt]; lia.
Qed.

(* The instructions of a text in address order: offset, length, instruction.
   Decoding stops at the first byte sequence outside the subset. *)
Fixpoint listing (fuel off : nat) (bs : list Z) : list (nat * nat * instr) :=
  match fuel with
  | O => []
  | S f =>
      match decode bs with
      | Some (n, i) => (off, n, i) :: listing f (off + n) (skipn n bs)
      | None => []
      end
  end.

(* An exact instruction stream cannot silently drop an undecodable suffix. *)
Definition instruction_text text :=
  exists ops, Forall (fun i => valid i = true) ops /\ flat_map encode ops = text.

Lemma listing_valid fuel : forall off text,
  Forall (fun i => valid i=true) (map snd (listing fuel off text)).
Proof.
  induction fuel; intros; cbn [listing]; [constructor|].
  destruct (decode text) as [[n i]|] eqn:D; [|constructor].
  constructor; [exact (proj1 (decode_sound _ _ _ D))|apply IHfuel].
Qed.

Lemma certify_text fuel text : flat_map encode (map snd (listing fuel 0 text)) = text ->
  instruction_text text.
Proof. intro H; eexists; split; [apply listing_valid|exact H]. Qed.

(* Rewrite [step pol s] into the execution of the instruction at RIP.
   [L : loaded s a text] and [P : rip s = a + Z.of_nat off], with [text] and
   [off] closed terms. The instruction and its length are computed. *)
Ltac stepping L P :=
  lazymatch type of L with
  | loaded ?s ?a ?text =>
      lazymatch type of P with
      | rip s = a + Z.of_nat ?off =>
          let d := eval vm_compute in (decode (skipn off text)) in
          lazymatch d with
          | Some (?n, ?i) =>
              let D := fresh "D" in
              assert (D : decode (skipn off text) = Some (n, i)) by (vm_compute; reflexivity);
              rewrite (step_loaded _ s a text off n i L P D ltac:(vm_compute; lia));
              clear D
          | None => fail "no instruction of the core subset decodes at this offset"
          end
      end
  end.

Lemma loaded_suffix s a xs ys : loaded s a (xs ++ ys) ->
  loaded s (a + Z.of_nat (length xs)) ys.
Proof.
  intros M j J. rewrite <- Z.add_assoc, <- Nat2Z.inj_add, M by (rewrite length_app;lia).
  rewrite app_nth2 by lia. f_equal. lia.
Qed.

(* The following bytes may be the rest of a straight-line block or the
   beginning of the caller continuation. Only the first instruction is read. *)
Lemma step_encoded pol s a i rest : valid i = true ->
  loaded s a (encode i ++ rest) -> rip s = a ->
  step pol s = exec pol i (a + Z.of_nat (length (encode i))) s.
Proof.
  intros V M At. destruct (encode_length _ V) as [_ Short].
  replace (a + Z.of_nat (length (encode i))) with (rip s + Z.of_nat (length (encode i))) by now rewrite At.
  apply (step_loaded _ s a (encode i ++ rest) 0); [exact M|now rewrite Z.add_0_r| |exact Short].
  exact (decode_encode i rest V).
Qed.

Lemma loaded_slice s base text off bytes :
 loaded s base text -> (off+length bytes<=length text)%nat ->
 firstn (length bytes) (skipn off text)=bytes ->
 loaded s (base+Z.of_nat off) bytes.
Proof.
 intros Map Extent E i I;rewrite <-Z.add_assoc,<-Nat2Z.inj_add,Map by lia.
 rewrite <-E,nth_firstn,nth_skipn,(proj2 (Nat.ltb_lt _ _) I);reflexivity.
Qed.
