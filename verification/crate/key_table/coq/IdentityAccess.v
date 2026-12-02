(* The builder's entry: it saves six registers, aligns its frame, writes the
   identity entry into the eight center rows using only stores, and starts
   the first digit. A permission to fetch the builder text suffices. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions Alignment.
From Ed25519Simd.KeyTable Require ObjectBytes Frame Image.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=ObjectBytes.symbol_bytes.
Definition permissions bias:=BlockAccess.text_only (bias+ObjectBytes.address) code.
Definition ticks:=(16+(8*9+3))%nat.

Definition prologue : list instruction := Eval vm_compute in
 match decode_block 16 [(0,code)] 0 with Some ops=>ops | None=>[] end.
Definition fill : list instruction := Eval vm_compute in
 match decode_block 9 [(0,code)] 50 with Some ops=>ops | None=>[] end.
Definition first : list instruction := Eval vm_compute in
 match decode_block 3 [(0,code)] 104 with Some ops=>ops | None=>[] end.
Lemma blocks : decode_block 16 [(0,code)] 0=Some prologue /\ decode_block 9 [(0,code)] 50=Some fill /\
 decode_block 3 [(0,code)] 104=Some first.
Proof. vm_compute;repeat split. Qed.

Definition row dst (j:nat):=dst+1280+2720*Z.of_nat j.

(* A qword of memory given byte by byte. *)
Lemma qword t a v : 0<=v<2^64 -> (forall b,(b<8)%nat -> byte t (a+Z.of_nat b)=byte_of v (Z.of_nat b)) -> load 8 t a=v.
Proof. intros V B;rewrite (load8_bytes _ _ _ B);apply w64_small,V. Qed.
Lemma zero_bytes v i : (forall j,v j=0) -> vbytes v i=0.
Proof. intro Z;unfold vbytes,byte_of;now rewrite Z. Qed.

Section Entry.
Variables (bias sp pt dst:Z) (pol:policy).
Local Notation o:=(bias+ObjectBytes.address).
Local Notation perm:=(permissions bias).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (stack:1200<=sp<2^64) (point:0<=pt<2^64) (room:0<=dst /\ dst+21760<=2^64)
 (save:forall x,sp-48<=x<sp -> writable pol x=true)
 (rows:forall x,dst<=x<dst+21760 -> writable pol x=true)
 (apart:dst+21760<=sp-48 \/ sp<=dst).
Local Lemma text j : (j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true.
Proof. apply BlockAccess.text_executable. Qed.

Definition entered c t:=reg t RSP=Frame.staging sp /\ reg t RBP=sp-8 /\ reg t R12=pt /\ reg t RBX=8 /\
 load 8 t (sp-8)=reg c RBP /\ load 8 t (sp-16)=reg c RBX /\ load 8 t (sp-24)=reg c R12 /\
 load 8 t (sp-32)=reg c R13 /\ load 8 t (sp-40)=reg c R14 /\ load 8 t (sp-48)=reg c R15.

Lemma prolog c : loaded c o code -> rip c=w64(o+0) -> reg c RSP=sp -> reg c RDI=pt -> reg c RSI=dst -> reg c RDX=8 ->
 exists t,G.run perm pol 16 c=Some t /\ rip t=w64(o+50) /\ entered c t /\
 reg t R13=dst+1280 /\ reg t R14=dst+1280 /\ reg t RAX=row dst 0 /\ reg t RCX=8 /\ (forall j,lane t 0 j=0) /\
 (forall x,x<sp-48 \/ sp<=x -> byte t x=byte c x).
Proof.
 intros Map PC SP DI SI DX;unfold entered,row;cbn [Z.of_nat].
 symbolic Map fit ro text (proj1 blocks).
 - intro j;rewrite Z.lxor_nilpotent;reflexivity.
 - intros x X;sym_eval;reflexivity.
Qed.
Lemma iteration c j : (j<8)%nat -> loaded c o code -> rip c=w64(o+50) ->
 reg c RAX=row dst j -> reg c RCX=Z.of_nat(8-j) -> (forall i,lane c 0 i=0) ->
 exists t,G.run perm pol 9 c=Some t /\ rip t=w64(o+(if (S j=?8)%nat then 104 else 50)) /\
 reg t RAX=w64(row dst (S j)) /\ reg t RCX=Z.of_nat(8-S j) /\ (forall i,lane t 0 i=0) /\
 (forall r,r<>RAX -> r<>RCX -> reg t r=reg c r) /\
 (forall i,(i<20)%nat -> load 8 t (row dst j+8*Z.of_nat i)=Image.identity_word (Z.of_nat i)) /\
 (forall x,x<row dst j \/ row dst j+160<=x -> byte t x=byte c x).
Proof.
 intros J Map PC AX CX Zero;unfold row in *.
 destruct (Nat.eqb_spec (S j) 8) as [Last|More].
 all: symbolic Map fit ro text (proj1 (proj2 blocks)).
 all: try (intros r A C;sym_eval;reflexivity).
 all: try (intros x X;sym_eval;reflexivity).
 all: intros i I;do 20 (destruct i as [|i];[shelve|]);lia.
 Unshelve.
 all: match goal with |- context [Image.identity_word ?k] =>
   let v:=eval vm_compute in (Image.identity_word k) in change (Image.identity_word k) with v end.
 all: apply qword;[lia|intros b B;sym_eval;first [rewrite zero_bytes by exact Zero;reflexivity|f_equal;lia]].
Qed.

Lemma row_fits j : (j<8)%nat -> 0<=row dst j /\ row dst j+160<=dst+21760.
Proof. intro J;unfold row;lia. Qed.

(* Rows [j] to 7 receive the identity entry. *)
Lemma fill_rows fuel : forall j c,(fuel+j=8)%nat -> loaded c o code ->
 rip c=w64(o+(if (j=?8)%nat then 104 else 50)) -> reg c RAX=w64(row dst j) -> reg c RCX=Z.of_nat(8-j) ->
 (forall i,lane c 0 i=0) ->
 exists t,G.run perm pol (9*fuel) c=Some t /\ rip t=w64(o+104) /\
 (forall r,r<>RAX -> r<>RCX -> reg t r=reg c r) /\
 (forall k i,(j<=k<8)%nat -> (i<20)%nat -> load 8 t (row dst k+8*Z.of_nat i)=Image.identity_word (Z.of_nat i)) /\
 (forall x,x<row dst j \/ dst+21760<=x -> byte t x=byte c x).
Proof.
 induction fuel as [|fuel IH];intros j c Left Map PC AX CX Zero.
 - replace j with 8%nat in * by lia;exists c;split;[reflexivity|].
   split;[exact PC|split;[reflexivity|split;[intros;lia|reflexivity]]].
 - assert (J:(j<8)%nat) by lia;rewrite (proj2 (Nat.eqb_neq j 8) ltac:(lia)) in PC.
   rewrite w64_small in AX by (pose proof (row_fits j J);lia).
   replace (9*S fuel)%nat with (9+9*fuel)%nat by lia.
   destruct (iteration c j J Map PC AX CX Zero) as (u & Run & At & AX' & CX' & Zero' & Same & Row & Rest).
   destruct (IH (S j) u ltac:(lia) (run_loaded _ _ _ _ _ _ _ Run Map ro) At AX' CX' Zero')
     as (t & Tail & End & Same' & Rows & Rest').
   exists t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run Tail)|split;[exact End|split;[|split]]].
   + intros r A C;rewrite Same',Same by assumption;reflexivity.
   + intros k i K I;destruct (Nat.eq_dec k j) as [->|Later].
     * rewrite <-(Row i I);apply load_ext;intros b B;apply Rest';unfold row in *;lia.
     * apply Rows;[lia|exact I].
   + intros x X;rewrite Rest',Rest;[reflexivity|unfold row in *;lia|unfold row in *;lia].
Qed.

Theorem initialize c : loaded c o code -> rip c=w64(o+0) ->
 reg c RSP=sp -> reg c RDI=pt -> reg c RSI=dst -> reg c RDX=8 ->
 exists t,G.run perm pol ticks c=Some t /\ rip t=w64(o+124) /\ entered c t /\
 reg t R13=dst+1280+160 /\ reg t R14=dst+1280-160 /\ reg t R15=1 /\
 (forall j i,(j<8)%nat -> (i<20)%nat -> load 8 t (row dst j+8*Z.of_nat i)=Image.identity_word (Z.of_nat i)) /\
 (forall x,~(sp-48<=x<sp) -> ~(dst<=x<dst+21760) -> byte t x=byte c x).
Proof.
 intros Map PC SP DI SI DX.
 destruct (prolog c Map PC SP DI SI DX) as (a & First & At & Frame & A13 & A14 & AX & CX & Zero & Saved).
 destruct (fill_rows 8 0 a eq_refl (run_loaded _ _ _ _ _ _ _ First Map ro) At
   ltac:(rewrite AX,w64_small by (pose proof (row_fits 0 ltac:(lia));lia);reflexivity) CX Zero)
   as (b & Loop & Back & Same & Rows & Rest).
 assert (Map':loaded b o code) by exact (run_loaded _ _ _ _ _ _ _ Loop (run_loaded _ _ _ _ _ _ _ First Map ro) ro).
 assert (B13:reg b R13=dst+1280) by (rewrite Same by discriminate;exact A13).
 assert (B14:reg b R14=dst+1280) by (rewrite Same by discriminate;exact A14).
 assert (Last:exists t,G.run perm pol 3 b=Some t /\ rip t=w64(o+124) /\ reg t R13=dst+1280+160 /\
   reg t R14=dst+1280-160 /\ reg t R15=1 /\ (forall r,r<>R13 -> r<>R14 -> r<>R15 -> reg t r=reg b r) /\
   forall x,byte t x=byte b x).
 { symbolic Map' fit ro text (proj2 (proj2 blocks)).
   intros r A B C;sym_eval;reflexivity. }
 destruct Last as (t & Start & End & T13 & T14 & T15 & Kept & Bytes).
 exists t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ First (Permissions.run_append _ _ _ _ _ _ _ Loop Start))|].
 split;[exact End|split;[|split;[exact T13|split;[exact T14|split;[exact T15|split]]]]].
 - destruct Frame as (F1 & F2 & F3 & F4 & L1 & L2 & L3 & L4 & L5 & L6).
   assert (Keep:forall x,~(dst<=x<dst+21760) -> byte t x=byte a x).
   { intros x X;rewrite Bytes,Rest;[reflexivity|pose proof (row_fits 0 ltac:(lia));unfold row in *;lia]. }
   assert (Word:forall y,y+8<=dst \/ dst+21760<=y -> load 8 t y=load 8 a y).
   { intros y Y;apply load_ext;intros k K;apply Keep;lia. }
   unfold entered;rewrite !Kept,!Same by discriminate;rewrite !Word by lia;auto 11.
 - intros j i J I;transitivity (load 8 b (row dst j+8*Z.of_nat i));[apply load_ext;intros;apply Bytes|apply Rows;[lia|exact I]].
 - intros x S D;rewrite Bytes,Rest by (pose proof (row_fits 0 ltac:(lia));unfold row in *;lia);apply Saved;lia.
Qed.

End Entry.
