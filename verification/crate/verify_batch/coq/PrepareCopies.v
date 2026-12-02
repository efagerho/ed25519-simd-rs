(* The batch frame's pointer table and the staged copies of the encodings:
   pointer cells, source bytes and copy destinations. *)
From Coq Require Import ZArith.
From Machine.core.theory Require Import ByteRanges.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.Decode Require DecoderBytes.
Local Open Scope Z_scope.

Definition common := CommonBytes.address.
Definition decoder := DecoderBytes.address.
Definition dest dst j (sig:bool) := dst+32*Z.of_nat j+(if sig then 256 else 0).
Definition table_view m table (ptr:nat->bool->Z) := forall j (sig:bool),(j<8)%nat ->
 read_word m (table+(if sig then 64 else 0)+8*Z.of_nat j)=ptr j sig.
Definition source_view (original m:bytes) (ptr:nat->bool->Z) := forall j sig k,(j<8)%nat -> 0<=k<32 -> m(ptr j sig+k)=original(ptr j sig+k).
Definition staged (original m:bytes) dst (ptr:nat->bool->Z) lanes := forall j sig k,(j<lanes)%nat -> 0<=k<32 ->
 m(dest dst j sig+k)=original(ptr j sig+k).
