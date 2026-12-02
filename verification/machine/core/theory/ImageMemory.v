(* Construct an initial memory containing all bytes of disjoint linked
   symbols at one load bias. Outside these symbols the caller supplies RAM. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State.
From Machine.core.theory Require Import Program Images.
Local Open Scope Z_scope.

Fixpoint contents (images:list image) (rest:Z->Z) (x:Z) := match images with
 | nil=>rest x
 | (base,bs)::tail=>if Images.within x (base,bs) then nth (Z.to_nat(x-base)) bs 0 else contents tail rest x
 end.

Definition disjoint (a:image) (b:image) :=
 (fst a+Z.of_nat(length(snd a))<=?fst b) || (fst b+Z.of_nat(length(snd b))<=?fst a).
Definition valid_bytes bs:=forallb (fun x=>(0<=?x)&&(x<?256)) bs.
Fixpoint compatible (images:list image) :=match images with
 | nil=>true | im::tail=>valid_bytes (snd im) && forallb (disjoint im) tail && compatible tail end.

Lemma byte_range bs i : valid_bytes bs=true -> (i<length bs)%nat -> 0<=nth i bs 0<256.
Proof.
 intros All I;apply forallb_forall with (x:=nth i bs 0) in All;[|apply nth_In,I].
 rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in All;exact All.
Qed.

Lemma inside x a bs : Images.within x (a,bs)=true <-> a<=x<a+Z.of_nat(length bs).
Proof. unfold Images.within;cbn [fst snd];now rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. Qed.

Lemma mapped images slide rest s : compatible images=true ->
 (forall x,mem s (slide+x)=contents images rest x) ->
 forall a bs,In (a,bs) images -> loaded s (slide+a) bs.
Proof.
 intros Good Memory a bs Member i I;unfold byte;rewrite <-Z.add_assoc,Memory;clear Memory.
 induction images as [|[b raw] tail IH];[contradiction|].
 cbn [compatible snd] in Good;apply andb_true_iff in Good as [Head Tail];apply andb_true_iff in Head as [Valid Apart].
 cbn [contents]. destruct Member as [Eq|M].
 - injection Eq as -> ->. rewrite (proj2 (inside (a+Z.of_nat i) a bs) ltac:(lia)).
   replace (a+Z.of_nat i-a) with (Z.of_nat i) by ring;rewrite Nat2Z.id;apply Z.mod_small,byte_range;assumption.
 - apply forallb_forall with (x:=(a,bs)) in Apart;[|exact M].
   unfold disjoint in Apart;cbn [fst snd] in Apart;rewrite orb_true_iff,!Z.leb_le in Apart.
   destruct (Images.within _ _) eqn:Hit;[apply inside in Hit;lia|].
   apply IH;assumption.
Qed.

Lemma outside images rest x :
 (forall a bs,In (a,bs) images -> x<a \/ a+Z.of_nat(length bs)<=x) ->
 contents images rest x=rest x.
Proof.
 induction images as [|[a bs] tail IH];intro Away;[reflexivity|].
 cbn [contents];destruct (Images.within _ _) eqn:Hit.
 - apply inside in Hit;specialize (Away _ _ (or_introl eq_refl));lia.
 - apply IH;intros b raw I;apply (Away _ _ (or_intror I)).
Qed.
