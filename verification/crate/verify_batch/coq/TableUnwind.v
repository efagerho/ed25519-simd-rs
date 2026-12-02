(* The key-table builder's frame, buffers and images at the caller's CALL,
   inside what the batch caller lends. *)
From Coq Require Import List ZArith Znumtheory Lia.
From Machine Require Import sym.regions.WordBounds sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Ed25519Simd.KeyTable Require NativeBuilder BuilderNative Frame.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require TableEntry BatchDecode.
Import ListNotations. Local Open Scope Z_scope.

Lemma images pol : forall sym,In sym BuilderNative.images -> In sym (children pol).
Proof.
 intros sym [<-|[<-|[<-|[<-|[]]]]];[apply TableEntry.image|apply BatchDecode.decode_in|apply BatchDecode.helper_in|].
 apply in_or_app;left;do 15 right;left;reflexivity.
Qed.

Lemma loan pol e : placement e -> forall x,NativeBuilder.footprint (TableEntry.frame pol e)
 (TableEntry.point e) (TableEntry.tables e) x -> writable e x.
Proof.
 intros P x [Stack|[Point|Table]];unfold TableEntry.frame,common_top,Rows.frame,sp,TableEntry.point,TableEntry.tables in *;
 destruct pol;unfold writable,span,sp;intuition lia.
Qed.

Lemma buffers pol e : placement e -> let t:=TableEntry.frame pol e in
 KeyTable.Frame.placement [] 8 t (TableEntry.point e) (TableEntry.tables e) /\ word64(t+8).
Proof.
 intros P t;destruct(stack_ok _ P) as [[L H] S];destruct(scratch_ok _ P) as [[B E] A];pose proof(scratch_stack _ P) as Sep.
 assert (SP:t mod 16=8).
 { unfold t,TableEntry.frame,common_top,Rows.frame;fold (sp e);destruct pol.
   - replace (sp e-1000-8-0-112) with (sp e+(-70)*16) by ring;now rewrite Z.mod_add by lia. }
 assert (Pt:(TableEntry.point e) mod 64=0).
 { unfold TableEntry.point;replace (scratch e+1024) with (scratch e+16*64) by ring;now rewrite Z.mod_add by lia. }
 assert (Dst:(TableEntry.tables e) mod 8=0).
 { assert (R:scratch e mod 8=0) by (rewrite (Zmod_div_mod 8 64) by (try lia;exists 8;reflexivity);now rewrite A).
   unfold TableEntry.tables;replace (scratch e+3584) with (scratch e+448*8) by ring;now rewrite Z.mod_add by lia. }
 split;[split;[exact SP|split;[exact Pt|split;[exact Dst|]]]|].
 all: unfold t,TableEntry.frame,common_top,Rows.frame,sp,TableEntry.point,TableEntry.tables,KeyTable.Frame.stack_depth,
       disjoint,fits64,word64 in *;change (Z.of_nat 8) with 8;destruct pol;repeat split;try lia;intros r c _ [].
Qed.
