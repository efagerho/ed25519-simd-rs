(* Four little-endian qwords in the native point screen. The high bit
   encodes the sign of x. All bounds and equalities below concern y. *)
From Coq Require Import ZArith Lia Bool.
From Curve25519 Require Import Field.
From Curve25519.group Require Import PointAdmission.
Local Open Scope Z_scope.

Definition pack a b c d := a+2^64*b+2^128*c+2^192*d.
Definition word z := 0<=z<2^64.
Definition limbs a b c h := word a /\ word b /\ word c /\ 0<=h<2^63.
Definition bad a b c h :=
 (b=0 /\ c=0 /\ h=0 /\ a<=1) \/
 (b=2^64-1 /\ c=2^64-1 /\ h=2^63-1 /\ 2^64-20<=a) \/
 (a=0xb027b2c28f95e826 /\ b=0xf098eff289f4c345 /\ c=0x3933c6d305acdfd5 /\ h=0x05fc536d880238b1) \/
 (a=0x4fd84d3d706a17c7 /\ b=0x0f67100d760b3cba /\ c=0xc6cc392cfa53202a /\ h=0x7a03ac9277fdc74e).

Local Lemma unpack_unique a b c h a' b' c' h' :
 limbs a b c h -> limbs a' b' c' h' ->
 (pack a b c h=pack a' b' c' h' <-> a=a' /\ b=b' /\ c=c' /\ h=h').
Proof.
 unfold limbs,word,pack. intros A B;split;[|intros [-> [-> [-> ->]]];reflexivity].
 assert (digit:forall x x' u u',0<=x<2^64 -> 0<=x'<2^64 ->
  x+2^64*u=x'+2^64*u' -> x=x' /\ u=u').
 { intros x x' u u' X X' E. destruct(Z.lt_trichotomy u u') as [H|[->|H]];lia. }
 intro E. assert (E0:a+2^64*(b+2^64*(c+2^64*h))=a'+2^64*(b'+2^64*(c'+2^64*h'))) by lia.
 apply digit in E0 as [D T];try tauto. apply digit in T as [F U];try tauto.
 apply digit in U as [G H];tauto.
Qed.

Local Lemma excluded y limit (P Q:Prop) :
 (1<y<limit /\ ~P /\ ~Q) <-> ~(y<=1 \/ limit<=y \/ P \/ Q).
Proof. intuition lia. Qed.

Theorem word_screen a b c d : word a -> word b -> word c -> word d ->
 (admitted (pack a b c d) <-> ~bad a b c (d mod 2^63)).
Proof.
 intros A B C D;set(h:=d mod 2^63).
 assert(H:0<=h<2^63) by (apply Z.mod_pos_bound;lia).
 assert(Raw:pack a b c d mod 2^255 = pack a b c h).
 { unfold pack; replace (a+2^64*b+2^128*c+2^192*d)
    with (a+2^64*b+2^128*c+2^192*h+(d/2^63)*2^255).
   - rewrite Z.mod_add by discriminate. apply Z.mod_small;unfold word in *;lia.
   - pose proof(Z.div_mod d (2^63) ltac:(discriminate));fold h in H0;lia. }
 assert (L:limbs a b c h) by (repeat split;unfold word in *;lia).
 assert (Eq1:pack a b c h=order8_y <-> a=0xb027b2c28f95e826 /\ b=0xf098eff289f4c345 /\ c=0x3933c6d305acdfd5 /\ h=0x05fc536d880238b1).
 { change order8_y with (pack 0xb027b2c28f95e826 0xf098eff289f4c345 0x3933c6d305acdfd5 0x05fc536d880238b1).
   apply unpack_unique;[exact L|unfold limbs,word;repeat split;vm_compute;discriminate]. }
 assert (Eq2:pack a b c h=prime-order8_y <-> a=0x4fd84d3d706a17c7 /\ b=0x0f67100d760b3cba /\ c=0xc6cc392cfa53202a /\ h=0x7a03ac9277fdc74e).
 { change (prime-order8_y) with (pack 0x4fd84d3d706a17c7 0x0f67100d760b3cba 0xc6cc392cfa53202a 0x7a03ac9277fdc74e).
   apply unpack_unique;[exact L|unfold limbs,word;repeat split;vm_compute;discriminate]. }
 unfold admitted;rewrite Raw;unfold bad;fold h;cbv zeta.
 assert (Low : pack a b c h<=1 <-> b=0 /\ c=0 /\ h=0 /\ a<=1).
 { unfold pack,word in *;lia. }
 assert (High : prime-1<=pack a b c h <->
    b=2^64-1 /\ c=2^64-1 /\ h=2^63-1 /\ 2^64-20<=a).
 { unfold pack,word,prime in *;lia. }
 rewrite Eq1,Eq2,<-Low,<-High.
 apply excluded.
Qed.
