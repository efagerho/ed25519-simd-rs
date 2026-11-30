(* Screen a compressed Edwards point before or after ordinary decoding.
   Both signs have the same order. *)
From Coq Require Import ZArith Lia Field.
From Coqprime.elliptic Require GZnZ.
From Curve25519 Require Import Field.
From Curve25519.group Require Import PrimeField Affine Cofactor PointEncoding.
Local Open Scope Z_scope.

Definition order8_y := 0x05fc536d880238b13933c6d305acdfd5f098eff289f4c345b027b2c28f95e826.
Definition admitted w :=
 let v := w mod 2^255 in 1 < v < prime-1 /\ v <> order8_y /\ v <> prime-order8_y.

Local Open Scope fp_scope.

(* When x²+y²=0, the curve equation becomes d·y⁴+2·y²-1=0.
   Its two roots in y² are c² and a nonsquare. *)
Local Definition c := residue order8_y.
Local Definition other := (0-1)/(d*(c*c)).

Local Lemma order8_axis P :
 x P*x P + y P*y P = 0 <-> y P = c \/ y P = -c.
Proof.
 set (u := y P*y P). set (v := x P*x P).
 pose proof (on_edwards P) as E. unfold on_curve in E.
 assert (Curve : u-v = 1+d*v*u) by (unfold u,v;rewrite E;ring).
 assert (Factor : d*(u-c*c)*(u-other) = d*u*u+(1+1)*u-1).
 { assert (A : -(d*(c*c+other)) = 1+1) by (apply GZnZ.zirr;vm_compute;reflexivity).
   assert (B : d*(c*c)*other = (0-1)) by (apply GZnZ.zirr;vm_compute;reflexivity).
   replace (d*(u-c*c)*(u-other)) with
     (d*u*u+ (-(d*(c*c+other)))*u + d*(c*c)*other) by ring.
   rewrite A,B;ring. }
 assert (Roots : d*u*u+(1+1)*u-1 = 0 <-> y P=c \/ y P= -c).
 { rewrite <- Factor, !product_zero.
   assert (D : d <> 0) by (vm_compute;discriminate).
   assert (N : u <> other) by (apply nonsquare_by_euler;vm_compute;discriminate).
   assert (S : u-c*c = (y P-c)*(y P+c)) by (unfold u;ring).
   rewrite S, product_zero. split.
   - intros [[Bad|[H|H]]|H].
     + contradiction.
     + left;replace (y P) with ((y P-c)+c) by ring;rewrite H;ring.
     + right;replace (y P) with ((y P+c)-c) by ring;rewrite H;ring.
     + exfalso;apply N;replace u with ((u-other)+other) by ring;rewrite H;ring.
   - intros [H|H];left;right;[left|right];rewrite H;ring. }
 rewrite <- Roots. split.
 - intro H. assert (V : v = -u) by (replace v with ((v+u)-u) by ring;rewrite H;ring).
   rewrite V in Curve. replace (d*u*u+(1+1)*u-1) with ((u- -u)-(1+d*(-u)*u)) by ring.
   rewrite Curve;ring.
 - intro H. assert (Prod : (v+u)*(1+d*u)=0).
   { replace ((v+u)*(1+d*u)) with
       ((d*u*u+(1+1)*u-1)-((u-v)-(1+d*v*u))) by ring.
     rewrite H,Curve;ring. }
   apply product_zero in Prod as [Done|Impossible];[exact Done|].
   apply Roots in H as [Y|Y];unfold u in Impossible;rewrite Y in Impossible;
     vm_compute in Impossible;discriminate.
Qed.

Local Close Scope fp_scope.

Theorem admitted_decoded w P : 0 <= w < 2^256 -> decodes w P ->
 (admitted w <-> w=compression P /\ multiple 8 P <> identity).
Proof.
 intros Bound Dec. destruct Dec as [Y Sign]. set (v := w mod 2^255) in *.
 assert (Range : 0 <= v < 2^255) by (apply Z.mod_pos_bound;lia).
 assert (Values : v < prime -> GZnZ.val prime (y P) = v).
 { intro H. rewrite Y. change (v mod prime = v). apply Z.mod_small;lia. }
 assert (R8 : GZnZ.val prime c = order8_y) by reflexivity.
 assert (R8m : GZnZ.val prime (-c)%fp = prime-order8_y) by reflexivity.
 unfold admitted;fold v. split.
 - intros [Range' [A B]]. assert (Value := Values ltac:(lia)).
   assert (NZ : multiple 8 P <> identity).
   { rewrite eight_identity_iff, !product_zero,order8_axis.
     intros [[X|Zero]|[Root|Root]].
     - pose proof (on_edwards P) as Curve;unfold on_curve in Curve;rewrite X in Curve.
       assert (Sq:(y P*y P=1)%fp) by (ring_simplify in Curve;exact Curve).
       assert (Prod:((y P-1)*(y P+1)=0)%fp) by (replace ((y P-1)*(y P+1))%fp with (y P*y P-1)%fp by ring;rewrite Sq;ring).
       apply product_zero in Prod as [H|H].
       + assert (U:y P=1%fp) by (replace (y P) with ((y P-1)+1)%fp by ring;rewrite H;ring).
         rewrite U in Value;change (1=v) in Value;lia.
       + assert (U:y P=(0-1)%fp) by (replace (y P) with ((y P+1)-1)%fp by ring;rewrite H;ring).
         rewrite U in Value;change (prime-1=v) in Value;lia.
     - rewrite Zero in Value;change (0=v) in Value;lia.
     - rewrite Root,R8 in Value;congruence.
     - rewrite Root,R8m in Value;congruence. }
   split;[eapply canonical_decoded;[exact Bound|split;eassumption|fold v;lia|exact NZ]|exact NZ].
 - intros [Canonical Strong]. pose proof (strict_encoding_y_range _ Strong) as H.
   rewrite <-Canonical in H;fold v in H. split;[exact H|].
   pose proof (Values ltac:(lia)) as Value.
   assert (NoRoot : y P <> c /\ y P <> (-c)%fp).
   { rewrite eight_identity_iff, !product_zero, order8_axis in Strong;tauto. }
   assert (Eng : forall a b:fp, GZnZ.val prime a=GZnZ.val prime b -> a=b)
     by (intros [a A] [b B];apply GZnZ.zirr).
   split;intro Bad;destruct NoRoot as [A B];[apply A|apply B];
     apply Eng;rewrite Value,Bad;reflexivity.
Qed.
