(* A call of stage_round for pair [n]: from the state its CALL reaches, the
   callee's contract stages the three operands of the round at RDI. Every
   selected row lies in a table supplied at ladder entry, whose bytes the
   ladder has not changed. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core Require Access.
From Machine.core.theory Require Import Basics Reads Memory Program.
From Machine.core.theory Require Permissions Policy SysV ByteRanges.
From Machine Require Import sym.regions.MemoryGeometry.
From Curve25519 Require Import SignedRadix16.
From Ed25519Simd.StageRound Require Audit ObjectBytes.
From Ed25519Simd.FullLadder Require Import Operands.
Import ListNotations. Local Open Scope Z_scope.
Module SA := Ed25519Simd.StageRound.Audit.
Module G := Machine.core.Access.
Local Notation raw:=Ed25519Simd.StageRound.ObjectBytes.symbol_bytes.

Section Stage.
Variables (st base:Z) (c0:state) (perm:G.permissions) (pol:policy).
Hypotheses (stage:SA.native raw)
 (fit:0<=st /\ st+Z.of_nat(length raw)<=2^64)
 (text:forall x,st<=x<st+Z.of_nat(length raw) -> G.executable perm x=true)
 (out:8<=base /\ base+3520<=2^64) (aligned:base mod 64=0)
 (code:st+Z.of_nat(length raw)<=base-8 \/ base+3520<=st)
 (inputs:forall a n,In (a,n) (external_ranges c0) -> 0<=a /\ a+n<=2^64 /\ (a+n<=base-8 \/ base+3520<=a))
 (reads:forall a n x,In (a,n) (external_ranges c0) -> a<=x<a+n -> G.readable perm x=true)
 (slot:forall x,base-8<=x<base -> G.readable perm x=true)
 (writes:forall x,base<=x<base+3520 -> writable pol x=true)
 (digits:signed_digits c0).

Section Entry.
Variables (n:nat) (u:state).
Hypotheses (pair:(n<32)%nat) (SP:reg u RSP=base-8) (DI:reg u RDI=base) (SI:reg u RSI=reg c0 RSI)
 (DX:reg u RDX=reg c0 RDX) (CX:reg u RCX=reg c0 RCX) (R8':reg u R8=reg c0 R8) (R9':reg u R9=Z.of_nat n)
 (kept:forall a m x,In (a,m) (external_ranges c0) -> a<=x<a+m -> byte u x=byte c0 x).
Local Lemma pointer_range : In (reg c0 RSI,64) (external_ranges c0).
Proof. left;reflexivity. Qed.
Local Lemma table_range j : (j<8)%nat -> In (key_table c0 j,17*160) (external_ranges c0).
Proof. intro J;apply in_or_app;right;apply in_map_iff;exists j;split;[reflexivity|apply in_seq;lia]. Qed.
Local Lemma base_range : In (reg c0 RDX,273*120) (external_ranges c0).
Proof. right;left;reflexivity. Qed.
Local Lemma digit_range r : r=RCX \/ r=R8 -> In (reg c0 r,512) (external_ranges c0).
Proof. intros [->| ->];[do 2 right;left|do 3 right;left];reflexivity. Qed.

Local Lemma same_load a m y : In (a,m) (external_ranges c0) -> a<=y -> y+8<=a+m -> load 8 u y=load 8 c0 y.
Proof. intros I L H;apply load_ext;intros k K;apply (kept a m);[exact I|lia]. Qed.

Lemma key_view j : (j<8)%nat -> SA.key_table u j=key_table c0 j.
Proof. intro J;unfold SA.key_table;rewrite SI;apply (same_load _ _ _ pointer_range);lia. Qed.
Lemma digit_view r j p : (r=RCX \/ r=R8) -> (j<8)%nat -> (p<=1)%nat ->
 SA.digit u r j (Z.of_nat p)=digit c0 r j (2*n+p).
Proof.
 intros R J P;unfold SA.digit,SA.digit_addr,digit;f_equal.
 assert (G:reg u r=reg c0 r) by (destruct R as [-> | ->];assumption).
 rewrite G,R9';replace (reg c0 r+64*Z.of_nat j+2*Z.of_nat n+Z.of_nat p) with
   (reg c0 r+64*Z.of_nat j+Z.of_nat (2*n+p)) by lia.
 apply (kept (reg c0 r) 512);[apply digit_range,R|lia].
Qed.
Lemma selected_view k j : (j<8)%nat -> SA.selected u k j=table_address c0 j (affine k) (weight c0 j n k).
Proof.
 intro J;destruct k;unfold SA.selected,SA.parity,table_address,affine,weight.
 - change 1 with (Z.of_nat 1);rewrite key_view,digit_view by (auto;lia);rewrite Nat.add_1_r;ring.
 - change 1 with (Z.of_nat 1);change 0 with (Z.of_nat 0).
   rewrite !digit_view by (auto;lia);rewrite Nat.add_0_r,Nat.add_1_r,DX;ring.
 - change 0 with (Z.of_nat 0);rewrite key_view,digit_view by (auto;lia);rewrite Nat.add_0_r;ring.
Qed.

(* The row a lane selects lies in its table. *)
Lemma selected_range k j : (j<8)%nat -> exists a m,In (a,m) (external_ranges c0) /\
 a<=table_address c0 j (affine k) (weight c0 j n k) /\
 table_address c0 j (affine k) (weight c0 j n k)+8*Z.of_nat (SA.columns k)<=a+m.
Proof.
 intro J;pose proof (legal_weight c0 j n k digits pair J) as L;unfold legal_index in L.
 destruct k;cbn [affine SA.columns] in *;unfold table_address.
 - exists (key_table c0 j),(17*160);split;[apply table_range,J|lia].
 - exists (reg c0 RDX),(273*120);split;[exact base_range|lia].
 - exists (key_table c0 j),(17*160);split;[apply table_range,J|lia].
Qed.

Lemma placed : SA.placement st (Z.of_nat(length raw)) u.
Proof.
 assert (Src:forall a m,In (a,m) (external_ranges c0) -> SA.source u a m).
 { intros a m I;destruct (inputs a m I) as (A & B & C);split;[unfold fits64;lia|].
   red;rewrite DI;lia. }
 constructor;rewrite ?DI,?SP.
 - unfold fits64;lia.
 - exact aligned.
 - split;[unfold fits64;lia|red;rewrite ?DI,?SP;lia].
 - split;[unfold fits64;rewrite ?DI,?SP;lia|red;rewrite ?DI,?SP;lia].
 - lia.
 - rewrite SI;apply Src,pointer_range.
 - intros j J;rewrite key_view by exact J;apply Src,table_range,J.
 - rewrite DX;apply Src,base_range.
 - intros r [-> | ->];[rewrite CX|rewrite R8'];
   apply Src,digit_range;auto.
 - rewrite R9';lia.
 - intros r j p R J P;replace p with (Z.of_nat (Z.to_nat p)) by lia;rewrite digit_view by (auto;lia).
   apply digits;[destruct R as [-> | ->];auto|exact J|lia].
Qed.

Lemma readable x : G.readable (SA.access u st raw) x=true -> G.readable perm x=true.
Proof.
 intro R;apply existsb_exists in R as [[a m] [Member Inside]];apply Permissions.within_spec in Inside.
 destruct Member as [Eq|[Eq|Lane]].
 - injection Eq as <- <-;change (reg u RSI<=x<reg u RSI+64) in Inside;rewrite SI in Inside.
   exact (reads _ _ _ pointer_range Inside).
 - injection Eq as <- <-;change (reg u RSP<=x<reg u RSP+8) in Inside;rewrite SP in Inside;apply slot;lia.
 - apply in_flat_map in Lane as [j [J Slot]];apply in_seq in J.
   destruct Slot as [Eq|[Eq|Rows]].
   + injection Eq as <- <-;unfold SA.digit_addr in Inside.
     change (reg u RCX+64*Z.of_nat j+2*reg u R9+0<=x<reg u RCX+64*Z.of_nat j+2*reg u R9+0+2) in Inside.
     rewrite CX,R9' in Inside;apply (reads _ _ _ (digit_range RCX ltac:(auto)));lia.
   + injection Eq as <- <-;unfold SA.digit_addr in Inside.
     change (reg u R8+64*Z.of_nat j+2*reg u R9+0<=x<reg u R8+64*Z.of_nat j+2*reg u R9+0+2) in Inside.
     rewrite R8',R9' in Inside;apply (reads _ _ _ (digit_range R8 ltac:(auto)));lia.
   + apply in_map_iff in Rows as [k [Eq _]].
     assert (Ea:a=SA.selected u k j) by congruence;assert (Em:m=8*Z.of_nat (SA.columns k)) by congruence;subst a m.
     rewrite selected_view in Inside by lia.
     destruct (selected_range k j ltac:(lia)) as (a & m & I & Lo & Hi).
     apply (reads _ _ _ I);lia.
Qed.

Theorem staged : loaded u st raw -> rip u=w64 st ->
 exists k t,G.run perm pol k u=Some t /\ rip t=load 8 u (base-8) /\ reg t RSP=base /\
 (forall g,In g SysV.callee_saved -> reg t g=reg u g) /\
 (forall x,~(base<=x<base+3520) -> byte t x=byte u x) /\
 forall k col lane,(col<SA.columns k)%nat -> (lane<8)%nat ->
   load 8 t (base+64*Z.of_nat(SA.first_row k+col)+8*Z.of_nat lane)=
   table_row c0 lane (affine k) (weight c0 lane n k) col.
Proof.
 intros Map PC;assert (Len:0<Z.of_nat(length raw)) by (vm_compute;reflexivity).
 rewrite <-(w64_small st) in Map by lia;rewrite <-PC in Map.
 destruct (stage u Map ltac:(rewrite PC,w64_small by lia;exact placed)) as (k & t & Run & Ret & Rows).
 rewrite PC,w64_small in Run by lia.
 assert (Stores:forall x,writable (SA.policy u) x=true -> writable pol x=true).
 { intros x X;apply Permissions.within_spec in X;rewrite DI in X;apply writes,X. }
 exists k,t;split.
 - eapply Permissions.run_weaken;[exact Stores| |exact readable|].
   + intros x X;apply Permissions.within_spec in X;apply text,X.
   + exact Run.
 - destruct Ret as (Link & Top & Saved);split;[rewrite Link,SP;reflexivity|split;[rewrite Top,SP,w64_small;lia|split]].
   + intros g G;apply Saved,SysV.saved_number,G.
   + split.
     * intros x X;apply (Policy.run_confined _ _ _ _ (Permissions.run_erases _ _ _ _ _ Run)).
       apply Bool.not_true_is_false;intro W;apply X;apply Permissions.within_spec in W;rewrite DI in W;exact W.
     * intros kd col lane C L;rewrite <-DI,Rows by assumption;rewrite selected_view by exact L.
       destruct (selected_range kd lane L) as (a & m & I & Lo & Hi).
       unfold table_row;apply (same_load a m _ I);[lia|destruct kd;cbn [SA.columns] in *;lia].
Qed.
End Entry.
End Stage.
