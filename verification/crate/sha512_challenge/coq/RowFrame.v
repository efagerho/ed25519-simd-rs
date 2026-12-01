(* The row loader changes three integer temporaries and one row register.
   Its descriptor arrays, block offset, return slot and other rows survive. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Reads Permissions.
From Ed25519Simd.Sha512Challenge Require Image.
Import ListNotations.

Definition saved g := g<>RAX /\ g<>RCX /\ g<>R10.
Record frame (z:nat) (s t:state) : Prop := {
  memory : forall a,byte t a=byte s a;
  integer : forall g,saved g -> reg t g=reg s g;
  vector : forall q k,q<>z -> lane t q k=lane s q k
}.
Lemma same z s : frame z s s.
Proof. constructor;auto. Qed.
Lemma compose z s u t : frame z s u -> frame z u t -> frame z s t.
Proof. intros [A B C] [D E F];constructor;[intro;now rewrite D,A|intros;now rewrite E,B|intros;now rewrite F,C]. Qed.

Ltac updates :=
 constructor;[reflexivity|intros g [A [B C]]|intros q k N];
 unfold set_zf; repeat first [progress autorewrite with reads | rewrite reg_set_reg_other by congruence | rewrite lane_set_vec_other by assumption];reflexivity.

Lemma partial z pol next i s t : In i (Image.partial_ops z) -> exec pol i next s=Some t -> frame z s t.
Proof.
 cbn [Image.partial_ops In]. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
 cbn [exec width_bits];repeat match goal with |- context [if ?b then _ else _] => destruct b end;
 intros [= <-];updates.
Qed.
Lemma load z pol next i s t : i=Image.full_instruction z \/ i=Image.empty_instruction z ->
 exec pol i next s=Some t -> frame z s t.
Proof. intros [E|E];subst i;cbn [Image.full_instruction Image.empty_instruction exec];intros [= <-];updates. Qed.
Lemma move_pc z s pc : frame z s (with_pc s pc).
Proof. updates. Qed.
