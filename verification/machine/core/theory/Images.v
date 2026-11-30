(* Fetching instructions and literals from relocated, immutable symbol images. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Import Basics RoundTrip Program Policy Memory.
Import ListNotations.
Local Open Scope Z_scope.

(* The linked images: each is a load address and its bytes. An instruction
   is decoded from the image containing [pc]; it may not run past that
   image's end. A literal is eight bytes of one image. *)
Definition image := (Z * list Z)%type.
Definition within (pc : Z) (im : image) : bool :=
  (fst im <=? pc) && (pc <? fst im + Z.of_nat (length (snd im))).
Definition fetch (images : list image) (pc : Z) : option (nat * instr) :=
  match find (within pc) images with
  | Some (a, bs) => decode (firstn 15 (skipn (Z.to_nat (pc - a)) bs))
  | None => None
  end.
Definition literal (images : list image) (x : Z) : option Z :=
  match find (fun im => within x im && within (x + 7) im) images with
  | Some (a, bs) => Some (le_value (firstn 8 (skipn (Z.to_nat (x - a)) bs)))
  | None => None
  end.

Lemma member_map_eq {A B} (f g : A -> B) xs : map f xs = map g xs ->
  forall x, In x xs -> f x = g x.
Proof.
  induction xs as [|a xs IH]; [intros _ x []|]. cbn. intros [= H T] x [<-|X];
    [exact H|now apply IH].
Qed.

Lemma loaded_after pol n s t a bs : run pol n s=Some t -> loaded s a bs ->
  (forall i,(i<length bs)%nat -> writable pol (a+Z.of_nat i)=false) -> loaded t a bs.
Proof.
  intros Run Map Outside i I;unfold byte;rewrite (run_confined _ _ _ _ Run _ (Outside _ I));apply Map,I.
Qed.

Section Loaded.
Variable slide : Z.
Variable images : list image.

Definition images_ok (c : state) : Prop :=
  forall a bs, In (a, bs) images ->
    loaded c (slide + a) bs /\ 0 <= slide + a /\ slide + a + Z.of_nat (length bs) <= 2^64.

Lemma find_in {A} (p : A -> bool) l x : find p l = Some x -> In x l /\ p x = true.
Proof.
  induction l as [|y l IH]; cbn [find]; [discriminate|].
  destruct (p y) eqn:P; [intros [= <-]; split; [left; reflexivity|exact P]|].
  intro F. destruct (IH F) as [I Q]. split; [right; exact I|exact Q].
Qed.

(* The instruction the walker fetches is the one the core machine steps. *)
Lemma fetch_step pol c pc len i : images_ok c -> rip c = w64 (slide + pc) ->
  fetch images pc = Some (len, i) ->
  step pol c = exec pol i (slide + pc + Z.of_nat len) c.
Proof.
  intros Im P F. unfold fetch in F.
  destruct (find (within pc) images) as [[a bs]|] eqn:Fd; [|discriminate].
  destruct (find_in _ _ _ Fd) as [In W]. unfold within in W. cbn [fst snd] in W.
  apply andb_true_iff in W as [W1 W2]. apply Z.leb_le in W1. apply Z.ltb_lt in W2.
  destruct (Im a bs In) as [L [A0 A1]].
  assert (R : rip c = slide + pc) by (rewrite P; apply w64_small; lia).
  set (k := Z.to_nat (pc - a)) in F.
  assert (Win : window c = firstn 15 (skipn k bs) ++ skipn (length (firstn 15 (skipn k bs))) (window c)).
  { apply starts_with.
    - rewrite window_length, length_firstn. lia.
    - intros n N. rewrite length_firstn, length_skipn in N.
      rewrite window_nth by lia. rewrite nth_firstn.
      replace (n <? 15)%nat with true by (symmetry; apply Nat.ltb_lt; lia). rewrite nth_skipn.
      rewrite R. replace (slide + pc + Z.of_nat n) with (slide + a + Z.of_nat (k + n)) by (unfold k; lia).
      apply L. lia. }
  unfold step. rewrite Win, (decode_app _ _ _ F), R. reflexivity.
Qed.

Lemma fetch_valid pc len i : fetch images pc = Some (len, i) -> valid i = true.
Proof.
  unfold fetch. destruct (find (within pc) images) as [[a bs]|]; [|discriminate].
  intro D. exact (proj1 (decode_sound _ _ _ D)).
Qed.

(* A literal the walker reads is the value the machine loads. *)
Lemma literal_load c x z : images_ok c -> literal images x = Some z -> load 8 c (w64 (slide + x)) = z.
Proof.
  intros Im L. unfold literal in L.
  destruct (find (fun im => within x im && within (x + 7) im) images) as [[a bs]|] eqn:Fd;
    [|discriminate].
  rewrite <- (some_inj _ _ L). destruct (find_in _ _ _ Fd) as [In W].
  apply andb_true_iff in W as [W1 W2]. unfold within in W1, W2. cbn [fst snd] in W1, W2.
  apply andb_true_iff in W1 as [W1 _]. apply andb_true_iff in W2 as [_ W2].
  apply Z.leb_le in W1. apply Z.ltb_lt in W2.
  destruct (Im a bs In) as [Ld [A0 A1]].
  rewrite w64_small by lia.
  replace (slide + x) with (slide + a + Z.of_nat (Z.to_nat (x - a))) by lia.
  apply load_loaded; [exact Ld|lia].
Qed.

Definition readonly (pol : policy) := forall a bs, In (a, bs) images ->
  forall k, (k < length bs)%nat -> writable pol (slide + a + Z.of_nat k) = false.

Lemma images_after pol n s t : readonly pol -> images_ok s ->
  run pol n s = Some t -> images_ok t.
Proof.
  intros Out Im Run a bs In. destruct (Im a bs In) as [Ld Range]. split; [|exact Range].
  eapply loaded_after;[exact Run|exact Ld|apply Out,In].
Qed.
End Loaded.

(* A single symbol may be entered or resumed at any instruction offset. *)
Lemma one_image {origin} s raw : loaded s origin raw ->
 (0<=origin /\ origin+Z.of_nat(length raw)<=2^64) -> images_ok origin [(0,raw)] s.
Proof. intros Map Fit a bs [Eq|[]];injection Eq as <- <-;now rewrite Z.add_0_r. Qed.

Lemma one_readonly {origin raw pol} :
 (forall j,(j<length raw)%nat -> writable pol (origin+Z.of_nat j)=false) ->
 readonly origin [(0,raw)] pol.
Proof. intros Safe a bs [Eq|[]];injection Eq as <- <-;now rewrite Z.add_0_r. Qed.
