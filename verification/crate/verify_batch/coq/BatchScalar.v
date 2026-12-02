From Machine.core.theory Require Basics.
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Bits State.
From Machine Require Import sym.regions.FlatMemory.
From Ed25519Simd.SignatureScalar Require ObjectBytes.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Rows Image Return LoadedImage PrepareNative.
Import ListNotations. From Ed25519Simd.VerifyBatch Require BatchWindow.
Local Open Scope Z_scope.

Definition first_symbol pol := match pol with Zip215=>common end.
Definition scalar_code := SignatureScalar.ObjectBytes.symbol_bytes.
Definition scalar_size := Z.of_nat(length scalar_code).
Definition common_top pol e := Rows.frame e-8-(match pol with Zip215=>0 end).

Lemma in_common pol : In (common,CommonBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;left;reflexivity. Qed.

Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition caller_word entry e m :=
 read_word m (Rows.frame e-8)=Bits.w64(entry+offset Prepared).
Definition return_slots (_:policy) (_:Z) := caller_word.

Lemma slots_preserved pol bias entry e m m' :
 (forall x,common_top pol e<=x<Rows.frame e -> m' x=m x) ->
 return_slots pol bias entry e m -> return_slots pol bias entry e m'.
Proof.
 intros Same Root;unfold return_slots,caller_word in *;rewrite <-Root;apply Basics.read_le_ext.
   intros k K;apply Same;unfold common_top;destruct pol;lia.
Qed.

Definition saved_outputs pol e m :=
 let top:=common_top pol e in
 read_word m (top-24)=State.reg e State.RSI /\ read_word m (top-32)=Return.output e /\ read_word m (top-16)=BatchWindow.next_count e /\ read_word m (top-40)=Return.scratch e /\
 BatchWindow.next_descriptor e (read_word m (top-8)).

Lemma keep_saved_outputs pol e m m' :
 preserved (fun x=>common_top pol e-40<=x<common_top pol e) m m' ->
 saved_outputs pol e m -> saved_outputs pol e m'.
Proof.
 intros M [C [O [L [S Cursor]]]];unfold saved_outputs;repeat split;[rewrite <-C|rewrite <-O|rewrite <-L|rewrite <-S|intros Long;rewrite <-(Cursor Long)].
 all: apply preserved_read with (outside:=fun x=>common_top pol e-40<=x<common_top pol e);[exact M|intros k K;change (0<=k<8) in K;lia].
Qed.
End Iteration.
