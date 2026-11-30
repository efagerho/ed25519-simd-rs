From Coq Require Import ZArith Lia.
From Machine.core Require Bits State.
From Machine.core.theory Require Import ByteRanges BitWords.
From Machine.core.theory Require Basics.
Local Open Scope Z_scope.
(* A nested call can use the half-open interval [top-depth,top). Its CALL
   writes the top eight bytes of that interval before the callee runs. *)
Definition outside top depth x := ~(top-depth<=x<top).

Lemma read_outside top depth before after a n :
 (forall x,outside top depth x -> after x=before x) ->
 disjoint (top-depth) depth a (Z.of_nat n) ->
 read_le n after a=read_le n before a.
Proof.
 intros Keep Apart;apply Basics.read_le_ext.
 intros k K;apply Keep;unfold outside,disjoint in *;lia.
Qed.


Lemma push_preserves before ret sp top depth :
 sp=top -> word64 (top-8) -> 8<=depth -> forall x,outside top depth x ->
 State.write_mem before (Bits.w64(sp-8)) 8 (Bits.byte_of ret) x=before x.
Proof. intros -> Fit Deep x X;rewrite Basics.w64_small by exact Fit;apply write_outside;unfold outside in X;lia. Qed.

Lemma call_frame before ret after sp top depth :
 sp=top -> word64 (top-8) -> 8<=depth ->
 (forall x,outside sp depth x -> after x=before x) ->
 (forall x,outside top depth x -> State.write_mem before (Bits.w64(sp-8)) 8 (Bits.byte_of ret) x=before x) /\
 (forall x,outside top depth x -> after x=before x) /\ read_word after top=read_word before top.
Proof. intros -> Fit Deep Keep;split;[now apply push_preserves|split;[exact Keep|]].
 apply (read_outside _ _ _ _ _ _ Keep);unfold disjoint;lia.
Qed.
