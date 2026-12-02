(* A masked vector store updates exactly the enabled qwords. These lemmas
   read each physical byte back and leave all register state available. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Memory Policy.
Local Open Scope Z_scope.

Section Lanes.
Variable (base:Z) (on:nat->bool) (value:nat->Z).
Fixpoint write_lanes (m:Z->Z) j n := match n with
 | O=>m
 | S rest=>let next:=if on j then write_mem m (base+8*Z.of_nat j) 8 (byte_of (value j)) else m in
   write_lanes next (S j) rest end.

Lemma stores pol n : forall j s,
 (forall i,(j<=i<j+n)%nat -> on i=true -> permitted pol (base+8*Z.of_nat i) 8=true) ->
 store_lanes pol s base on value j n=Some (with_mem s (write_lanes (mem s) j n)).
Proof.
 induction n as [|n IH];intros j s Perm;cbn [store_lanes write_lanes].
 - destruct s;reflexivity.
 - destruct (on j) eqn:Enabled.
   + unfold store;rewrite Perm by (lia || exact Enabled).
     apply IH;intros;apply Perm;lia || assumption.
   + apply IH;intros;apply Perm;lia || assumption.
Qed.

Lemma read_lane n : forall j m i k, 0<=k<8 ->
 write_lanes m j n (base+8*Z.of_nat i+k) =
 if ((j<=?i)&&(i<?j+n)&&on i)%nat then byte_of (value i) k else m (base+8*Z.of_nat i+k).
Proof.
 induction n as [|n IH];intros j m i k K;cbn [write_lanes].
 - destruct (Nat.leb_spec0 j i),(Nat.ltb_spec0 i (j+0));try lia;reflexivity.
 - rewrite IH by exact K. destruct (Nat.eq_dec i j) as [->|N].
   + rewrite (proj2 (Nat.leb_gt (S j) j) ltac:(lia)),Nat.leb_refl,
       (proj2 (Nat.ltb_lt j (j+S n)) ltac:(lia));cbn [andb].
     destruct (on j);[|reflexivity]. unfold write_mem.
     rewrite (proj2 (Z.leb_le (base+8*Z.of_nat j) (base+8*Z.of_nat j+k)) ltac:(lia)).
     replace (base+8*Z.of_nat j+k-(base+8*Z.of_nat j)) with k by ring.
     now rewrite (proj2 (Z.ltb_lt (base+8*Z.of_nat j+k) (base+8*Z.of_nat j+8)) ltac:(lia)).
   + assert (Outside:write_mem m (base+8*Z.of_nat j) 8 (byte_of (value j)) (base+8*Z.of_nat i+k)
        =m (base+8*Z.of_nat i+k)).
     { unfold write_mem;destruct (Z.leb_spec0 (base+8*Z.of_nat j) (base+8*Z.of_nat i+k)),(Z.ltb_spec0 (base+8*Z.of_nat i+k) (base+8*Z.of_nat j+8));try lia;reflexivity. }
     destruct (Nat.leb_spec0 (S j) i),(Nat.ltb_spec0 i (S j+n)),
       (Nat.leb_spec0 j i),(Nat.ltb_spec0 i (j+S n));try lia;
       cbn [andb];destruct (on j);now rewrite ?Outside.
Qed.
Lemma outside n : forall j m x, x<base+8*Z.of_nat j \/ base+8*Z.of_nat(j+n)<=x ->
 write_lanes m j n x=m x.
Proof.
 induction n as [|n IH];intros j m x Out;[reflexivity|]. cbn [write_lanes].
 rewrite IH by lia;destruct (on j);[|reflexivity]. unfold write_mem.
 destruct (Z.leb_spec0 (base+8*Z.of_nat j) x),(Z.ltb_spec0 x (base+8*Z.of_nat j+8));try lia;reflexivity.
Qed.
End Lanes.

Theorem qwords pol s a on value :
 (forall i,(i<8)%nat -> on i=true -> permitted pol (a+8*Z.of_nat i) 8=true) ->
 let t:=with_mem s (write_lanes a on value (mem s) 0 8) in
 store_lanes pol s a on value 0 8=Some t /\
 forall i k,(i<8)%nat -> 0<=k<8 -> byte t (a+8*Z.of_nat i+k)=
   if on i then byte_of (value i) k else byte s (a+8*Z.of_nat i+k).
Proof.
 intros Permit t;split.
 - apply stores;intros;apply Permit;lia || assumption.
 - intros i k I K;unfold t,byte;cbn [mem with_mem];rewrite read_lane by exact K.
   change (0+8)%nat with 8%nat;rewrite (proj2 (Nat.ltb_lt i 8) I);cbn [andb]. destruct (on i);[|reflexivity].
   apply Z.mod_small;unfold byte_of;apply Z.mod_pos_bound;lia.
Qed.
