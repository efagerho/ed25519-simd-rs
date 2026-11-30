(* A block decodes from linked bytes. Its last instruction may branch, call
   or return. Reaching the end of the supplied instruction budget also ends
   a block. Execution always takes register, flag and memory operands from
   the live core state. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Decode Step.
From Machine.core.theory Require Import Basics Policy Images.
Import ListNotations.
Local Open Scope Z_scope.

Definition transfer i :=
  match i with CALL _ | RET | JMP _ _ | JCC _ _ _ => true | _ => false end.

Definition instruction := (nat * instr)%type.

Fixpoint decode_block budget images off : option (list instruction) :=
  match budget with
  | O => Some []
  | S n =>
      match fetch images off with
      | None => None
      | Some (size, i) =>
          if transfer i then Some [(size, i)]
          else option_map (cons (size, i)) (decode_block n images (off + Z.of_nat size))
      end
  end.

(* The RIP check also rejects a block that tries to fall through after a
   nonsequential transfer. A block may finish at a wrapped instruction
   pointer; the caller chooses the next block using the actual returned RIP. *)
Fixpoint execute pol slide off code s : option state :=
  match code with
  | [] => Some s
  | (size, i) :: rest =>
      if rip s =? w64 (slide + off) then
        match exec pol i (slide + off + Z.of_nat size) s with
        | Some t => execute pol slide (off + Z.of_nat size) rest t
        | None => None
        end
      else None
  end.

Lemma execute_sound pol slide images budget :
  readonly slide images pol -> forall off code s t,
  images_ok slide images s -> decode_block budget images off = Some code ->
  execute pol slide off code s = Some t -> run pol (length code) s = Some t.
Proof.
  intros Out. induction budget as [|k IH]; intros off code s t Im D E.
  - injection D as <-. exact E.
  - cbn [decode_block] in D.
    destruct (fetch images off) as [[n i]|] eqn:F; [|discriminate].
    assert (cons_step : forall tail,
      execute pol slide off ((n,i)::tail) s = Some t ->
      exists u, step pol s = Some u /\ execute pol slide (off + Z.of_nat n) tail u = Some t).
    { intros tail H. cbn [execute] in H. destruct (rip s =? w64 (slide + off)) eqn:R; [|discriminate].
      apply Z.eqb_eq in R. rewrite (fetch_step slide images pol s off n i Im R F).
      destruct (exec pol i _ s) as [u|]; [eauto|discriminate]. }
    destruct (transfer i).
    + injection D as <-. destruct (cons_step _ E) as [u [S U]].
      cbn [execute] in U. injection U as <-. cbn [length run]. now rewrite S.
    + destruct (decode_block k images _) as [tail|] eqn:Tail; [|discriminate].
      injection D as <-. destruct (cons_step _ E) as [u [S U]].
      cbn [length run]. rewrite S. eapply IH; [|exact Tail|exact U].
      eapply (images_after _ _ _ 1 s u Out Im). cbn [run]. now rewrite S.
Qed.

(* Only the last instruction of a decoded block can change control flow.
   This follows from the core's instruction semantics for every constructor. *)
Lemma fallthrough pol i next s t : transfer i=false ->
  exec pol i next s=Some t -> rip t=w64 next.
Proof.
  destruct i; intros Branch; try discriminate Branch; unfold exec; intro One;
  repeat lazymatch type of One with
  | Some _ = Some _ => apply Policy.some_inj in One; subst t; reflexivity
  | None = Some _ => discriminate
  | option_map _ ?v = _ => destruct v eqn:?; cbn [option_map] in One
  | (match ?v with _ => _ end) = _ => destruct v eqn:?
  end.
Qed.

(* Recover the execution of a decoded block from an existing core run.
   The entry PC, immutable image, and decoded length determine its route. *)
Lemma execute_complete pol slide images budget : readonly slide images pol ->
  forall off code s t, images_ok slide images s -> rip s=w64(slide+off) ->
  decode_block budget images off=Some code ->
  run pol (length code) s=Some t -> execute pol slide off code s=Some t.
Proof.
  intro RO; induction budget as [|b IH]; intros off code s t Im PC Dec Run.
  - injection Dec as <-; exact Run.
  - cbn [decode_block] in Dec.
    destruct (fetch images off) as [[n i]|] eqn:F; [|discriminate].
    pose proof (fetch_step slide images pol s off n i Im PC F) as Fetch.
    destruct (transfer i) eqn:Jump.
    + injection Dec as <-. cbn [execute length run] in *.
      rewrite PC,Z.eqb_refl,<-Fetch; exact Run.
    + destruct (decode_block b images (off+Z.of_nat n)) as [tail|] eqn:Tail; [|discriminate].
      injection Dec as <-. cbn [execute length run] in *.
      rewrite PC,Z.eqb_refl,<-Fetch.
      destruct (step pol s) as [u|] eqn:One; [|discriminate].
      apply (IH _ _ _ _ (images_after _ _ _ 1 s u RO Im ltac:(cbn [run]; now rewrite One))).
      * rewrite Z.add_assoc; eapply fallthrough; [exact Jump|now rewrite <-Fetch].
      * exact Tail.
      * exact Run.
Qed.

Lemma run_app pol n : forall m s u t, run pol n s = Some u ->
  run pol m u = Some t -> run pol (n + m) s = Some t.
Proof.
  induction n as [|n IH]; intros m s u t H R.
  - injection H as <-. exact R.
  - cbn [Nat.add run] in *. destruct (step pol s); [eapply IH; eassumption|discriminate].
Qed.

Definition bytes (code : list instruction) :=
  fold_right (fun ni n => Z.of_nat (fst ni) + n) 0 code.

(* A mark records the return word and the caller's post-return RSP.
   Nested RETs must unwind the corresponding CALL. Only the outer RET
   can finish the walk, including when the caller PC lies in an image. *)
Definition mark := (Z * Z)%type.
Definition matches (m : mark) (s : state) :=
  (rip s =? fst m) && (reg s RSP =? snd m).
Definition caller (s : state) : mark :=
  (load 8 s (reg s RSP), w64 (reg s RSP + 8)).

(* Fuel counts decoded blocks. Each block contains at most [S width]
   instructions, so every successful iteration makes progress. *)
Fixpoint walk (fuel width : nat) pol slide images outer (nested : list mark) s
    : option (nat * state) :=
  match fuel with
  | O => None
  | S f =>
      let off := rip s - slide in
      match decode_block (S width) images off with
      | None => None
      | Some code =>
          match execute pol slide off code s with
          | None => None
          | Some t =>
              let resume stack := option_map (fun '(k,u) => ((length code + k)%nat,u))
                (walk f width pol slide images outer stack t) in
              match snd (last code (O,VZEROUPPER)) with
              | RET =>
                  match nested with
                  | [] => if matches outer t then Some (length code,t) else None
                  | m :: ms => if matches m t then resume ms else None
                  end
              | CALL _ => resume ((w64 (rip s + bytes code), w64 (reg t RSP + 8)) :: nested)
              | _ => resume nested
              end
          end
      end
  end.

Theorem walk_sound fuel width pol slide images outer : readonly slide images pol ->
  forall nested s k t, images_ok slide images s -> walk fuel width pol slide images outer nested s = Some (k,t) ->
  Step.run pol k s = Some t /\ matches outer t = true.
Proof.
  intro Out. induction fuel as [|f IH]; intros stk s k t Im W; [discriminate|].
  cbn [walk] in W.
  destruct (decode_block (S width) images (rip s - slide)) as [code|] eqn:D; [|discriminate].
  destruct (execute _ _ _ _ _) as [u|] eqn:E; [|discriminate].
  pose proof (execute_sound _ _ _ _ Out _ _ _ _ Im D E) as First.
  assert (Continue : forall stack, option_map (fun '(n,v) => ((length code + n)%nat,v))
      (walk f width pol slide images outer stack u) = Some (k,t) ->
      Step.run pol k s = Some t /\ matches outer t = true).
  { intros stack H. destruct (walk f width pol slide images outer stack u) as [[n v]|] eqn:R; [|discriminate].
    injection H as <- <-. destruct (IH stack u n v (images_after _ _ _ _ _ _ Out Im First) R) as [Run End].
    split; [eapply run_app; eassumption|exact End]. }
  destruct (snd (last code (O,VZEROUPPER))); try solve [eapply Continue; exact W].
  destruct stk as [|m ms]; cbn beta iota in W.
  - destruct (matches outer u) eqn:M; [|discriminate]. injection W as <- <-. auto.
  - destruct (matches m u); [eapply Continue; exact W|discriminate].
Qed.

Definition routine fuel width pol slide images s :=
  walk fuel width pol slide images (caller s) [] s.

Theorem routine_sound fuel width pol slide images s k t :
  readonly slide images pol -> images_ok slide images s ->
  routine fuel width pol slide images s = Some (k,t) ->
  Step.run pol k s = Some t /\ rip t = load 8 s (reg s RSP) /\ reg t RSP = w64 (reg s RSP + 8).
Proof.
  intros Out Im W. destruct (walk_sound _ _ _ _ _ _ Out _ _ _ _ Im W) as [Run M].
  unfold matches, caller in M. apply Bool.andb_true_iff in M as [PC SP].
  split; [exact Run|split; now apply Z.eqb_eq].
Qed.
