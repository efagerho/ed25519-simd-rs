(* What the entry placement gives every block: the frame below RSP, the
   staging buffer at [base_of], the accumulator at RDI, the five linked
   images, and the read and store permissions over them. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core Require Access.
From Machine.core.theory Require Import Basics Program ByteRanges.
From Machine.core.theory Require BlockAccess Permissions.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.StageRound Require ObjectBytes.
From Ed25519Simd.LadderStep Require LinkedBytes Callees Audit.
From Ed25519Simd.FullLadder Require Import LinkedBytes Operands Audit.
Import ListNotations. Local Open Scope Z_scope.

Section Frame.
Variables (slide:Z) (c:state).
Hypothesis P:placement slide c.
Local Notation top:=(reg c RSP).
Local Notation pt:=(reg c RDI).
Local Notation base:=(base_of c).

Lemma stack : 5032<=top /\ top+9<=2^64.
Proof. pose proof (frame_range _ _ P) as F;unfold fits64 in F;lia. Qed.
Lemma pad : 8<=pad_of c<=56.
Proof. destruct (entry_alignment _ _ P) as [<-|[<-|[<-|[<-|[]]]]];lia. Qed.
Lemma base_value : base=top-64-pad_of c-3520.
Proof. unfold base_of,staging;ring. Qed.
Lemma aligned : base mod 64=0.
Proof. exact (cache_aligned _ _ _ (child_layout _ _ P)). Qed.
Lemma point : 0<=pt /\ pt+1280<=2^64 /\ pt mod 64=0 /\ (pt+1280<=top-5032 \/ top+8<=pt).
Proof.
 pose proof (LA.point_fits _ _ _ _ _ (ladder_placement _ _ _ (child_layout _ _ P))) as F.
 pose proof (point_stack _ _ P) as D;pose proof (point_aligned _ _ _ (child_layout _ _ P)).
 unfold fits64,disjoint in *;lia.
Qed.
Lemma base_range : top-5032<=base-1360 /\ base+3520<=top-64.
Proof. pose proof pad;pose proof stack;rewrite base_value;lia. Qed.

Lemma read_stack x : top-5032<=x<top+8 -> G.readable (permissions slide c) x=true.
Proof. intro X;eapply RegionAccess.byte_region;[left;reflexivity|lia]. Qed.
Lemma read_point x : pt<=x<pt+1280 -> G.readable (permissions slide c) x=true.
Proof. intro X;eapply RegionAccess.byte_region;[right;left;reflexivity|lia]. Qed.
Lemma read_external a n x : In (a,n) (external_ranges c) -> a<=x<a+n -> G.readable (permissions slide c) x=true.
Proof. intros I X;eapply RegionAccess.byte_region;[right;right;exact I|exact X]. Qed.
Lemma write_stack x : top-5032<=x<top -> writable (store_policy c) x=true.
Proof. intro X;cbn [store_policy writable];apply orb_true_iff;right;apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia. Qed.
Lemma write_point x : pt<=x<pt+1280 -> writable (store_policy c) x=true.
Proof. intro X;cbn [store_policy writable];apply orb_true_iff;left;apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia. Qed.
Lemma written x : writable (store_policy c) x=true -> footprint c x.
Proof.
 cbn [store_policy writable];rewrite orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt;unfold footprint;tauto.
Qed.

(* Each linked text lies outside both writable regions. *)
Lemma text_image a bs : In (a,bs) texts -> In (a,Z.of_nat(length bs)) images.
Proof. intros [E|[E|[E|[E|[E|[]]]]]];injection E as <- <-;cbv [images In];tauto. Qed.
Lemma text_fit a bs : In (a,bs) texts -> 0<=slide+a /\ slide+a+Z.of_nat(length bs)<=2^64.
Proof. intro I;destruct (loaded_images _ _ P _ _ (text_image _ _ I)) as [F _];unfold fits64 in F;lia. Qed.
Lemma text_ro a bs : In (a,bs) texts -> forall j,(j<length bs)%nat -> writable (store_policy c) (slide+a+Z.of_nat j)=false.
Proof.
 intros I j J;destruct (loaded_images _ _ P _ _ (text_image _ _ I)) as [_ [D E]].
 apply Bool.not_true_is_false;intro W;apply written in W;unfold footprint,disjoint in *;lia.
Qed.
Lemma text_exec a bs : In (a,bs) texts -> forall x,slide+a<=x<slide+a+Z.of_nat(length bs) ->
 G.executable (permissions slide c) x=true.
Proof. intros I x X;eapply BlockAccess.image_member;[exact I|exact X]. Qed.
Lemma text_away a bs : In (a,bs) texts -> forall x,slide+a<=x<slide+a+Z.of_nat(length bs) -> ~footprint c x.
Proof. intros I x X F;destruct (loaded_images _ _ P _ _ (text_image _ _ I)) as [_ [D E]];unfold footprint,disjoint in *;lia. Qed.

Lemma external_away a n x : In (a,n) (external_ranges c) -> a<=x<a+n -> ~footprint c x.
Proof. intros I X F;destruct (source_regions _ _ P _ _ I) as [D E];unfold footprint,disjoint in *;lia. Qed.
End Frame.
