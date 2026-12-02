(* Composing walks of [Symbolic]: a block split in two, and the same walk
   written with another origin. A proof can then state a walk once for a
   block that occurs at several offsets, at offset zero of its own start.
   The second part extends [SymbolicPacking] to aligned 512-bit stores. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic SymbolicPacking.
Import ListNotations. Local Open Scope Z_scope.

Lemma walk_app read pol slide off a b post s :
 walk read pol slide off a (walk read pol slide (off+BlockWalk.bytes a) b post) s -> walk read pol slide off (a++b) post s.
Proof.
 revert off s;induction a as [|[n i] rest IH];intros off s W.
 - cbn [app];cbn [walk BlockWalk.bytes fold_right] in W;now rewrite Z.add_0_r in W.
 - cbn [app walk] in *;destruct W as [R A];split;[exact R|].
   destruct (exec pol i (slide+(off+Z.of_nat n)) s) as [t|];[|exact A].
   cbn [after] in *;apply IH;replace (off+Z.of_nat n+BlockWalk.bytes rest) with (off+BlockWalk.bytes ((n,i)::rest))
     by (unfold BlockWalk.bytes;cbn [fold_right fst];ring);exact A.
Qed.

Lemma walk_moved read pol code : forall slide off slide' off' post s, slide+off=slide'+off' ->
 walk read pol slide off code post s -> walk read pol slide' off' code post s.
Proof.
 induction code as [|[n i] rest IH];intros slide off slide' off' post s E W;[exact W|].
 cbn [walk] in *;replace (slide'+(off'+Z.of_nat n)) with (slide+(off+Z.of_nat n)) by lia.
 destruct W as [R A];split;[exact R|].
 destruct (exec pol i (slide+(off+Z.of_nat n)) s) as [t|];[|exact A].
 cbn [after] in *;exact (IH slide (off+Z.of_nat n) slide' (off'+Z.of_nat n) post t ltac:(lia) A).
Qed.

(* [SymbolicPacking] with aligned 512-bit stores. An aligned store executes
   as the unaligned one when its address is a multiple of 64; the
   interpreter admits it when the origin of the stores is aligned and the
   store's offset from it is. *)

Section Aligned.
Variables (base : gpr -> option Z) (allow : Z -> bool) (limit : Z) (kb : nat -> nat -> option bool).
Definition unaligned (i : instr) : instr :=
 match i with VMOVstore true a k src => VMOVstore false a k src | _ => i end.
Definition aligned_ok (i : instr) : bool :=
 match i with
 | VMOVstore true (Mem g None disp) _ _ =>
     match base g with Some b => (b + disp_value 64 disp) mod 64 =? 0 | None => false end
 | VMOVstore true _ _ _ => false
 | _ => true end.
Definition abstract_aligned i R M := if aligned_ok i then abstract base allow limit kb (unaligned i) R M else None.
Fixpoint interpret_aligned (code : list instruction) (R : file) (M : cells) : option (file * cells) :=
 match code with
 | [] => Some (R, M)
 | (_, i) :: rest => match abstract_aligned i R M with Some (R', M') => interpret_aligned rest R' M' | None => None end end.
End Aligned.

Section AlignedSound.
Variables (read : Z -> bool) (pol : policy) (slide : Z) (c : state) (dst limit : Z)
 (base : gpr -> option Z) (allow : Z -> bool) (kb : nat -> nat -> option bool).
Hypotheses (room : 0 <= dst /\ dst + limit <= 2^64)
 (allowed : forall k, allow k = true -> writable pol (dst + k) = true) (origin : dst mod 64 = 0).

Lemma unaligned_exec i R M R' M' s next : fixed dst base kb s -> aligned_ok base i = true ->
 abstract base allow limit kb (unaligned i) R M = Some (R', M') ->
 exec pol i next s = exec pol (unaligned i) next s /\ G.operand_reads s i next = G.operand_reads s (unaligned i) next.
Proof.
 intros F A Step;destruct i;try (split;reflexivity).
 destruct aligned;[|split;reflexivity].
 destruct a as [g [ix|] disp|rel];try discriminate A;cbn [aligned_ok] in A.
 destruct (base g) as [b|] eqn:B;[|discriminate A].
 cbn [unaligned abstract] in Step;destruct k;[|discriminate Step].
 rewrite B in Step;destruct (fits allow limit (b + disp_value 64 disp) 64) eqn:Fit;[|discriminate Step].
 apply Z.eqb_eq in A;unfold fits in Fit;rewrite !andb_true_iff,Z.eqb_eq,!Z.leb_le in Fit.
 destruct Fit as [[[_ L] H] _].
 split;[|reflexivity].
 cbn [exec unaligned tuple];rewrite !(ea_fixed dst limit base kb room s g b disp 64 next F B) by lia.
 replace ((dst + (b + disp_value 64 disp)) mod 64) with 0;[reflexivity|].
 rewrite Z.add_mod,origin,A by lia;reflexivity.
Qed.

Lemma abstract_aligned_step i R M R' M' s next : fixed dst base kb s -> agree c dst R M s ->
 abstract_aligned base allow limit kb i R M = Some (R', M') ->
 spans read (G.operand_reads s i next) /\
 exists t, exec pol i next s = Some t /\ rip t = w64 next /\ vector_only s t /\ agree c dst R' M' t.
Proof.
 intros F A Step;unfold abstract_aligned in Step.
 destruct (aligned_ok base i) eqn:Ok;[|discriminate Step].
 destruct (unaligned_exec i R M R' M' s next F Ok Step) as [E O].
 rewrite E,O;exact (abstract_step read pol c dst limit base allow kb room allowed (unaligned i) R M R' M' s next F A Step).
Qed.

Theorem interpret_aligned_walk : forall code off R M R' M' s post,
 rip s = w64 (slide + off) -> fixed dst base kb s -> agree c dst R M s ->
 interpret_aligned base allow limit kb code R M = Some (R', M') ->
 (forall t, vector_only s t -> agree c dst R' M' t -> rip t = w64 (slide + (off + BlockWalk.bytes code)) -> post t) ->
 walk read pol slide off code post s.
Proof.
 induction code as [|[n i] rest IH];intros off R M R' M' s post PC F A Run Post.
 - injection Run as <- <-;apply Post;[apply vector_only_refl|exact A|rewrite PC;f_equal;cbn;ring].
 - cbn [interpret_aligned] in Run;destruct (abstract_aligned base allow limit kb i R M) as [[R1 M1]|] eqn:S;[|discriminate].
   destruct (abstract_aligned_step i R M R1 M1 s (slide+(off+Z.of_nat n)) F A S) as [Reads (t & E & PCt & V & At)].
   cbn [walk];split;[exact Reads|rewrite E;cbn [after]].
   apply (IH (off+Z.of_nat n) R1 M1 R' M' t post PCt (fixed_after _ _ _ _ _ F V) At Run).
   intros u Vu Au PCu;apply Post;[exact (vector_only_trans _ _ _ V Vu)|exact Au|].
   rewrite PCu;f_equal;unfold BlockWalk.bytes;cbn [fold_right fst];ring.
Qed.
End AlignedSound.
