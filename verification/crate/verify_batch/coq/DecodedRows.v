(* A decoded point in the eight lanes of four field rows: limb bounds, the
   encoded Y and the represented point with Z = 1 for each decoding lane. *)
From Coq Require Import ZArith Lia.
From Curve25519.group Require Import PointDecoding.
From Machine Require Import sym.regions.ByteMemory.
From Curve25519 Require Import Edwards Radix51.
From Curve25519.group Require Import PrimeField Affine Representation.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Decode Require Import Decode.
From Curve25519 Require Radix51Digits.
From Ed25519Simd.VerifyBatch Require Import Policy BatchDecode.
From Ed25519Simd.VerifyBatch Require Return.
Local Open Scope Z_scope.

Local Definition same (f g:nat->Z):=forall i,(i<5)%nat -> f i=g i.
Local Lemma same_value f g : same f g -> value f=value g.
Proof. intro E;unfold value,Radix51Digits.pack;now rewrite (limbs_ext _ _ E). Qed.
Definition buffer sig e s:=buffer_words (State.byte s) (BatchDecode.point e sig).
Definition coord w j c i:=cell w (5*c+i)%nat j.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition encoded_y sig e (w:nat->Z) := forall j,(j<8)%nat ->
 let y:=coord w j 1 in BatchDecode.radix_digits y /\ limbs y=original_encoding sig e j mod 2^255.
Definition geometry sig e (w:nat->Z):=cache_bounds false w /\ encoded_y sig e w /\ forall j P,(j<8)%nat ->
 PointEncoding.decodes (original_encoding sig e j) P ->
 represents_point true (point_values w j) P /\ value(coord w j 2)=1%fp.


Lemma keep sig e s t : Return.preserved (Return.span (BatchDecode.point e sig) 1280) (State.byte s) (State.byte t) ->
 geometry sig e (buffer sig e s) -> geometry sig e (buffer sig e t).
Proof.
 intros M [B [Raw P]];assert (Eq:forall k,(k<160)%nat -> buffer sig e t k=buffer sig e s k).
 { intros k K;apply Return.preserved_read with (outside:=Return.span (BatchDecode.point e sig) 1280);[exact M|].
   intros i I;change (0<=i<8) in I;unfold Return.span;lia. }
 split;[intros i j I J;unfold cell;change (i<20)%nat in I;rewrite Eq by lia;apply B;assumption|].
 split.
 { intros j J;destruct(Raw j J) as [T Val];cbv zeta.
   assert (Y:same (coord (buffer sig e t) j 1) (coord (buffer sig e s) j 1)) by
    (intros i I;unfold coord,cell;apply Eq;lia).
   split;[intros i I;rewrite Y by exact I;apply T,I|rewrite <-Val;apply limbs_ext,Y]. }
 intros j G J R;destruct(P j G J R) as [Rep Z1];split;[now rewrite(point_values_ext _ _ _ Eq J)|].
 rewrite <-Z1;apply same_value;intros i I;unfold coord,cell;apply Eq;lia.
Qed.

End Iteration.
