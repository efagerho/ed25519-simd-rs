From Coq Require Import List ZArith Lia.
From Machine.core.theory Require Import ByteRanges.
Import ListNotations. Local Open Scope Z_scope.

(* A store carries the bytes consumed by the memory update. Several events
   with the same PC represent the enabled lanes of one masked instruction. *)
Record store := Store { pc : Z; address : Z; size : nat; payload : Z -> Z }.
Definition commit m w := write_bytes m (address w) (Z.of_nat (size w)) (payload w).
Definition replay (m : bytes) ws := fold_left commit ws m.
Definition touches w x := address w <= x < address w + Z.of_nat (size w).
Definition permits (region : Z -> Prop) w := forall x, touches w x -> region x.
Definition confined region ws := Forall (permits region) ws.

Lemma replay_app m xs ys : replay m (xs ++ ys) = replay (replay m xs) ys.
Proof. apply fold_left_app. Qed.

Lemma frame region ws : confined region ws -> forall m x, ~region x ->
 replay m ws x = m x.
Proof.
 induction 1 as [|w ws Allowed Tail IH]; intros m x Outside; [reflexivity|].
 change (replay (commit m w) ws x = m x). rewrite IH by assumption.
 apply write_outside. intro H. apply Outside, Allowed, H.
Qed.

Definition qword ip a v := Store ip a 8 (word_byte v).
Definition vector ip a v := Store ip a 64 (vector_byte v).
Definition masked_qwords ip a (enabled : nat -> bool) (v : nat -> Z) :=
 map (fun j => qword ip (a+8*Z.of_nat j) (v j)) (filter enabled (seq 0 8)).

Lemma masked_footprint ip a enabled v x :
 (exists w, In w (masked_qwords ip a enabled v) /\ touches w x) <->
 exists j, (j<8)%nat /\ enabled j=true /\ a+8*Z.of_nat j<=x<a+8*Z.of_nat j+8.
Proof.
 unfold masked_qwords. split.
 - intros [w [I X]]. apply in_map_iff in I as [j [<- J]].
   apply filter_In in J as [J E]. apply in_seq in J. exists j;split;[lia|split;assumption].
 - intros [j [J [E X]]]. exists (qword ip (a+8*Z.of_nat j) (v j));split;[apply in_map_iff;exists j;split;[reflexivity|];apply filter_In;split;[apply in_seq;lia|exact E]|exact X].
Qed.

Definition includes (parent child:Z->Prop) := forall x,child x -> parent x.
Lemma lend parent child ws : includes parent child -> confined child ws -> confined parent ws.
Proof. intros I H;unfold confined in *;rewrite Forall_forall in *;intros w W x X;apply I,(H w W),X. Qed.

Lemma replay_ext m m' ws : (forall x,m x=m' x) -> forall x,replay m ws x=replay m' ws x.
Proof.
 revert m m';induction ws as [|w t IH];intros m m' E x;[apply E|].
 apply IH;intro y;unfold commit,write_bytes;destruct (_ && _)%bool;auto.
Qed.
