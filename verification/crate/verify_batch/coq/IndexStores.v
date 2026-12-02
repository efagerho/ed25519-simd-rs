From Coq Require Import ZArith Lia.
From Machine Require Import sym.regions.FlatMemory.
From Ed25519Simd.VerifyBatch Require Import Return.
Local Open Scope Z_scope.

Definition index_slot frame j := frame+864+8*Z.of_nat j.
Definition metadata frame count idx m := read_word m (frame+928)=count /\
 forall j,(j<8)%nat -> read_word m (index_slot frame j)=idx j.
Definition allowed_inputs frame base := disjoint base 320 (frame+512) 424.

Lemma metadata_preserved frame active idx m m' :
 (forall x,frame+864<=x<frame+936 -> m' x=m x) -> metadata frame active idx m ->
 metadata frame active idx m'.
Proof.
 intros Same [A I];split;[rewrite <-A|intros j J;rewrite <- (I j J)].
 all: apply preserved_read with (outside:=fun x=>frame+864<=x<frame+936);
  [exact Same|intros k K;change (0<=k<8) in K;unfold index_slot;lia].
Qed.
