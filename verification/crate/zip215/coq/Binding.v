From Coq Require Import ZArith List Bool.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes.
From Ed25519Simd.Radix16 Require LinkedBytes.
From Ed25519Simd.FullLadder Require LinkedBytes.
From Ed25519Simd.Torsion Require ObjectBytes.
From Ed25519Simd.Zip215 Require Import Caller.
From Ed25519Simd.Zip215 Require CandidateBytes ScatterBytes DecodedBytes.
Import ListNotations. Open Scope Z_scope.

Definition wrappers := [Candidate;Scatter;Decoded].
Definition pc s := match s with
 | Candidate=>CandidateBytes.address | Scatter=>ScatterBytes.address
 | Decoded=>DecodedBytes.address
 | Digest=>Radix16.LinkedBytes.wrapper_pc | Ladder=>FullLadder.LinkedBytes.entry_pc
 | Torsion=>HelperBytes.address end.
Definition raw s := match s with
 | Candidate=>CandidateBytes.symbol_bytes | Scatter=>ScatterBytes.symbol_bytes
 | Decoded=>DecodedBytes.symbol_bytes
 | Digest=>Radix16.LinkedBytes.symbol_bytes | Ladder=>FullLadder.LinkedBytes.symbol_bytes
 | Torsion=>Torsion.ObjectBytes.symbol_bytes end.

Definition span a (bs:list Z) := (a,a+Z.of_nat(length bs)).
Fixpoint disjoint_images (images:list(Z*Z)) := match images with
 | []=>true | (a,b)::tail=>forallb (fun cd=>let '(c,d):=cd in (b<=?c)||(d<=?a)) tail &&
   disjoint_images tail end.
Definition linked images := disjoint_images images &&
 forallb (fun ab=>let '(a,b):=ab in (0<=?a)&&(b <? 2^64) &&
 forallb (fun cd=>b-fst cd <? 2^31) images) images.

Definition linked_image :=
 (forall s, In s wrappers -> image pc s=raw s /\ forallb (fits pc s) (order s)=true) /\
 HelperBytes.symbol_bytes=Torsion.ObjectBytes.symbol_bytes /\
 linked (map (fun s=>span (pc s)(raw s))
   (wrappers++[Digest;Ladder;Torsion]))=true.
