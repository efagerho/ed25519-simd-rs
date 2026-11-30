From Coq Require Import List Bool ZArith Lia.
From Ed25519Simd.Zip215 Require Import Caller.
Import ListNotations. Local Open Scope nat_scope.

(* Scatter invalid metadata returns failure before the offending store. With
   valid metadata, compare the shifted EAX to the original mask at each lane. *)
Record lanes := Lanes { active:nat; index:nat->nat; eligible:nat->bool }.
Definition positions m len := active m<=8 /\ forall j,j<active m -> index m j<len.
Definition write (out:nat->bool) at_ v i := if i=?at_ then v else out i.
Definition takes l e below dest := match successor Scatter l e below with
 | Some dst=>label_beq dst dest | None=>false end.
Fixpoint scatter_loop n j m len (mask:Z) out := match n with O=>Some out | S t=>
 if takes ReadIndex (index m j=?len) (index m j<?len) WriteLane &&
    takes WriteLane (S j=?active m) (S j<?active m) (match t with O=>Success | _=>ReadIndex end)
 then scatter_loop t (S j) m len (Z.shiftr mask 1)
 (write out (index m j) (eligible m j && Z.testbit mask 0)) else None end.
Definition scatter m len mask out := if takes LaneCount (active m=?8) (active m<?8) StartLanes &&
    takes StartLanes (active m=?0) false (match active m with O=>Success | _=>ReadIndex end)
 then scatter_loop (active m) 0 m len mask out else None.
Fixpoint place n j m (verdict:nat->bool) out := match n with O=>out | S t=>
 place t (S j) m verdict (write out (index m j) (eligible m j && verdict j)) end.
Lemma scatter_lanes m len mask out verdict : positions m len ->
 (forall j,j<active m -> Z.testbit mask (Z.of_nat j)=verdict j) ->
 scatter m len mask out=Some(place (active m) 0 m verdict out).
Proof.
 intros [N I] V. unfold scatter.
 assert (Ok:takes LaneCount (active m=?8) (active m<?8) StartLanes &&
   takes StartLanes (active m=?0) false (match active m with O=>Success | _=>ReadIndex end)=true).
 { clear -N. destruct (active m) as [|a];[reflexivity|].
   do 8 (destruct a as [|a];[reflexivity|]);lia. }
 rewrite Ok.
 assert (Loop:forall n j bits out, n+j=active m ->
  (forall k,k<n -> Z.testbit bits (Z.of_nat k)=verdict(j+k)) ->
  scatter_loop n j m len bits out=Some(place n j m verdict out)).
 { induction n;intros j bits o A B;[reflexivity|]. cbn [scatter_loop place].
   assert (Idx:(index m j <? len)=true) by (apply Nat.ltb_lt,I;lia). rewrite Idx.
   assert (To:takes WriteLane (S j=?active m) (S j<?active m) (match n with O=>Success | _=>ReadIndex end)=true).
   { destruct n;[assert (S j=active m) by lia;rewrite H,Nat.eqb_refl,Nat.ltb_irrefl;reflexivity|].
     assert ((S j<?active m)=true) by (apply Nat.ltb_lt;lia);rewrite H;reflexivity. }
   rewrite To. cbn [takes successor exit_of following order label_beq andb negb].
   specialize (B 0 ltac:(lia)) as Low. rewrite Nat.add_0_r in Low.
   change (Z.of_nat 0) with 0%Z in Low. rewrite Low. apply IHn;[lia|].
   intros k K. rewrite Z.shiftr_spec by lia. replace (Z.of_nat k+1)%Z with (Z.of_nat(S k)) by lia.
   replace (S j+k) with (j+S k) by lia. apply B;lia. }
 apply Loop;[lia|]. intros;apply V;auto.
Qed.
