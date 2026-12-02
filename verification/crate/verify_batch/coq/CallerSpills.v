From Coq Require Import ZArith Lia.
From Machine.core Require Import State.
From Machine Require Import sym.regions.FlatMemory.
From Ed25519Simd.VerifyBatch Require Import Rows Return.
Local Open Scope Z_scope.

Definition saved e m := forall x,sp e-40<=x<sp e -> m x=saved_memory e x.

Definition table_arguments e m:=read_word m (Rows.frame e+936)=reg e R8 /\ read_word m (Rows.frame e+944)=reg e R9.
Lemma keep_tables e m m' : (forall x,Rows.frame e+936<=x<Rows.frame e+952 -> m' x=m x) ->
 table_arguments e m -> table_arguments e m'.
Proof.
 intros Same [Id Base];split;[rewrite <-Id|rewrite <-Base];
 apply preserved_read with (outside:=fun x=>Rows.frame e+936<=x<Rows.frame e+952);
 [exact Same|intros k K;change (0<=k<8) in K;lia|exact Same|intros k K;change (0<=k<8) in K;lia].
Qed.
