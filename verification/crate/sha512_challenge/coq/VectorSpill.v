(* Consecutive aligned ZMM spills. Each instruction checks all 64 store
   permissions. The memory equation includes every byte of every row. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions.
Import ListNotations. Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.

Section Rows.
Variable base:gpr.
Variable displacement:Z.
Variable first:nat.
Definition disp i:=displacement+64*Z.of_nat i.
Definition store_row i:=VMOVstore true (Mem base None (disp_for 64 base (disp i))) 0 (first+i).
Definition code i n:=map store_row (seq i n).
Definition address s i:=reg s base+disp i.
Fixpoint written s i n (before:Z->Z) : Z->Z :=
 match n with O=>before | S k=>written s (S i) k
   (write_mem before (address s i) 64 (vbytes(lane s (first+i)%nat))) end.
Definition kept s t:=(forall g,reg t g=reg s g) /\ (forall z j,lane t z j=lane s z j) /\
 (forall k j,kbit t k j=kbit s k j) /\ zf t=zf s /\ cf t=cf s.

Lemma written_ext s n : forall i m m',(forall x,m x=m' x) -> forall x,written s i n m x=written s i n m' x.
Proof.
 induction n as [|n IH];intros i m m' E x;[apply E|]. cbn [written];apply IH;intro y.
 unfold write_mem;destruct (_ && _)%bool;[reflexivity|apply E].
Qed.

Lemma written_out s n : forall i m x,
 x<address s i \/ address s i+64*Z.of_nat n<=x -> written s i n m x=m x.
Proof.
 induction n as [|n IH];intros i m x Outside;[reflexivity|].
 cbn [written];rewrite IH by (unfold address,disp in *;lia).
 unfold write_mem;destruct (Z.leb_spec0 (address s i) x),(Z.ltb_spec0 x (address s i+64));cbn;try reflexivity;lia.
Qed.

(* At any selected row, the rest of the matrix has no effect on its bytes. *)
Lemma written_byte s n : forall i m row k,
 (i<=row<i+n)%nat -> 0<=k<64 ->
 written s i n m (address s row+k)=vbytes(lane s (first+row)%nat) k.
Proof.
 induction n as [|n IH];intros i m row k R K;[lia|];cbn [written].
 destruct (Nat.eq_dec i row) as [->|Other];[|apply IH;lia].
 rewrite written_out by (unfold address,disp;lia).
 unfold write_mem;destruct (Z.leb_spec0 (address s row) (address s row+k)),
   (Z.ltb_spec0 (address s row+k) (address s row+64));cbn [andb];try lia.
 now replace (address s row+k-address s row) with k by ring.
Qed.

Lemma read_row s t n i m row j : (forall x,byte t x=written s i n m x) -> (i<=row<i+n)%nat -> (j<8)%nat ->
 load 8 t (address s row+8*Z.of_nat j)=lane s (first+row)%nat j.
Proof.
 intros M R J;rewrite <-(w64_small (lane s (first+row)%nat j) (w64_range _)).
 apply load8_bytes;intros k K;rewrite <-Z.add_assoc,M,written_byte by lia;unfold vbytes.
 replace ((8*Z.of_nat j+Z.of_nat k)/8) with (Z.of_nat j) by (apply Z.div_unique with (r:=Z.of_nat k);lia).
 replace ((8*Z.of_nat j+Z.of_nat k) mod 8) with (Z.of_nat k) by (apply Z.mod_unique with (q:=Z.of_nat j);lia).
 now rewrite Nat2Z.id.
Qed.

Section Path.
Variables (pol:policy) (s:state) (total:nat).
Hypotheses (aligned:address s 0 mod 64=0) (low:0<=address s 0)
 (high:address s 0+64*Z.of_nat total<=2^64)
 (write:forall x,address s 0<=x<address s 0+64*Z.of_nat total -> writable pol x=true).

Lemma row_path n : forall i u at_pc, (i+n<=total)%nat -> kept s u -> rip u=w64 at_pc ->
 exists v,checked_path (fun _=>false) pol at_pc (code i n) u v /\
 rip v=w64(at_pc+Z.of_nat(length(flat_map encode (code i n)))) /\
 kept s v /\ forall x,byte v x=written s i n (byte u) x.
Proof.
 induction n as [|k IH];intros i u at_pc N Keep PC.
 - exists u;split;[constructor|split;[now rewrite Z.add_0_r|auto]].
 - pose (a:=address s i);pose (r:=(first+i)%nat).
   assert (Pos:a=address s 0+64*Z.of_nat i) by (unfold a,address,disp;cbn;ring).
   assert (Bound:0<=a /\ a+64<=2^64) by lia.
   assert (Align:a mod 64=0) by (rewrite Pos,Z.mul_comm,Z.mod_add by lia;exact aligned).
   assert (Allow:State.permitted pol a 64=true).
   { apply forallb_forall;intros j J;apply in_seq in J;apply write;lia. }
   set (next:=at_pc+Z.of_nat(length(encode(store_row i)))).
   set (t:=with_pc (with_mem u (write_mem (mem u) a 64 (vbytes(lane u r)))) next).
   pose proof Keep as [G [V _]].
   assert (Step:exec pol (store_row i) next u=Some t).
   { assert (EA:ea u 64 next (Mem base None (disp_for 64 base (disp i)))=a).
     { cbn [ea];rewrite disp_value_for,Z.add_0_r,G by lia.
       change (w64 a=a);apply w64_small;lia. }
     unfold store_row;cbn [exec tuple];rewrite EA,Align;cbn [Z.eqb negb andb Nat.eqb].
     unfold store;rewrite Allow;reflexivity. }
   destruct (IH (S i) t next ltac:(lia) Keep eq_refl) as (v & Tail & IR & End & M).
   exists v;split;[eapply next_instruction;[exact PC|intros b l []|exact Step|exact Tail]|].
   split;[|split;[exact End|]].
   + rewrite IR;f_equal.
     change (next+Z.of_nat(length(flat_map encode (code (S i) k)))=
             at_pc+Z.of_nat(length(encode(store_row i)++flat_map encode(code (S i) k)))).
     rewrite length_app,Nat2Z.inj_add;unfold next;ring.
   + intro x;rewrite M;cbn [written];apply written_ext;intro y.
     unfold t,byte;cbn [mem with_pc with_mem];fold a r;unfold write_mem.
     destruct (_ && _)%bool;[|reflexivity]. unfold vbytes;rewrite V;unfold byte_of;apply Z.mod_mod;lia.
Qed.
End Path.

Theorem run_rows text origin off n pol s : encoded_at text off (code 0 n) ->
 loaded s origin text -> 0<=origin -> origin+Z.of_nat(length text)<=2^64 ->
 (forall x,origin<=x<origin+Z.of_nat(length text)->writable pol x=false) ->
 address s 0 mod 64=0 -> 0<=address s 0 -> address s 0+64*Z.of_nat n<=2^64 ->
 (forall x,address s 0<=x<address s 0+64*Z.of_nat n->writable pol x=true) ->
 rip s=w64(origin+Z.of_nat off) ->
 exists t,Guard.run (Guard.Permissions (within origin (Z.of_nat(length text))) (fun _=>false))
   pol n s=Some t /\ rip t=w64(origin+Z.of_nat off+Z.of_nat(length(flat_map encode(code 0 n)))) /\
   kept s t /\ forall x,byte t x=written s 0 n (byte s) x.
Proof.
 intros [Room [Bytes Valid]] Map L H Text Al Lo Hi W At.
 destruct (row_path pol s n Al Lo Hi W n 0%nat s _ ltac:(lia) ltac:(repeat split;reflexivity) At)
   as (t & Path & PC & End).
 pose proof (path_in_image _ _ origin text off _ _ _ Path Valid Room Bytes Map L H Text) as Run.
 unfold code in Run;rewrite length_map,length_seq in Run;exists t;auto.
Qed.
End Rows.
