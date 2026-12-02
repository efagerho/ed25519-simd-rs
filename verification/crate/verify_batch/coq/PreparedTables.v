(* What the eight window tables built from the decoded keys mean, on any
   byte map that holds them. *)
From Coq Require Import ZArith Lia.
From Machine Require Import sym.regions.FlatMemory.
From Curve25519.group Require Import Affine Representation SignedMultiple.
From Ed25519Simd Require Import Wide51.
From Machine.core.theory Require Basics.
From Ed25519Simd.KeyTable Require NativeTable Audit.
From Ed25519Simd.PrepareChunk Require Caller.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require TableEntry DecodedRows BatchDecode.
Local Open Scope Z_scope.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition row e (m:Z->Z) j d i:=read_word m (scratch e+PrepareChunk.Caller.table_offset j+160*(8+d)+8*Z.of_nat i).
Definition table e m:=forall j d,(j<8)%nat -> -8<=d<=8 ->
 let v:=row e m j d in (forall i,(i<20)%nat -> 0<=v i<2^52) /\
 forall P,PointEncoding.decodes (BatchDecode.original_encoding false e j) P -> represents_cache (scalar_cache false v) (scale d P).

Lemma keep e m m' : (forall x,span (TableEntry.tables e) 21760 x -> m' x=m x) -> table e m -> table e m'.
Proof.
 intros M Tab j d J D;destruct(Tab j d J D) as [B R];cbv zeta.
 assert (E:forall i,(i<20)%nat -> row e m' j d i=row e m j d i).
 { intros i I;unfold row;apply Machine.core.theory.Basics.read_le_ext;intros k K;change (0<=k<8) in K;apply M.
   unfold span,TableEntry.tables,PrepareChunk.Caller.table_offset,PrepareChunk.Caller.tables_offset,PrepareChunk.Caller.table_stride;lia. }
 split;[intros i I;rewrite E by exact I;exact (B i I)|rewrite (NativeTable.cache_ext _ _ E);exact R].
Qed.

Theorem meaning e w m : DecodedRows.geometry false e w -> NativeTable.contents (TableEntry.tables e) w m -> table e m.
Proof.
 intros [Bounds [_ Seed]] Table j d J D.
 pose proof (NativeTable.signed_entry (TableEntry.tables e) w m j d Table Bounds J D) as [B R].
 assert (E:forall i,row e m j d i=read_word m (KeyTable.Audit.slot (TableEntry.tables e) j d i)).
 { intros i;unfold row,KeyTable.Audit.slot,NativeTable.slot,TableEntry.tables,PrepareChunk.Caller.table_offset,
    PrepareChunk.Caller.tables_offset,PrepareChunk.Caller.table_stride;f_equal;ring. }
 split;[intros i I;rewrite E;apply B,I|].
 intros P Dec;rewrite (NativeTable.cache_ext _ _ (fun i _=>E i));apply R,Seed;assumption.
Qed.
End Iteration.
