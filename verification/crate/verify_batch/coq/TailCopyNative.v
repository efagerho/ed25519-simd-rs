(* The tail-copy loop of the batch wrapper, proved once on the core machine.

   A short window copies eight 40-byte descriptors into the frame and
   repeats the last live row. One permission-checked core run gives the
   copied bytes, the confinement of the stores and the operand reads. No
   cursor record, store log or relation to one appears. [SelectionNative]
   uses the loop as part of the path from Choose to Stage. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.VerifyBatch Require Image.
Import ListNotations. Local Open Scope Z_scope.

(* The ten instructions at the loop head, and where a linked image has them. *)
Definition body : list instruction := Eval vm_compute in
 match decode_block 10 [(0,Image.local_code)] 639 with Some ops=>ops | None=>[] end.
Definition bound text := decode_block 10 [(0,text)] 639=Some body.
Lemma linked pc address text : Image.matches pc address text -> bound text.
Proof. intros [<- _];reflexivity. Qed.

(* Row [j] of the frame receives source row [min j (n-1)]. *)
Definition source base n j := base+40*Z.min (Z.of_nat j) (n-1).
Definition last base n := base+40*(n-1).
(* The loop may store to the eight frame rows and nowhere else. *)
Definition destination frame := Policy (Permissions.within frame 320).

Section Loop.
Variables (perm:G.permissions) (o:Z) (text:list Z) (frame base n:Z).
Hypotheses (code:bound text) (fit:0<=o /\ o+Z.of_nat(length text)<=2^64)
 (fetch_ok:forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (read_ok:forall x,base<=x<base+40*n -> G.readable perm x=true)
 (rows:1<=n<=8) (source_fit:0<=base /\ base+40*n<=2^64) (frame_fit:0<=frame /\ frame+320<=2^64)
 (text_apart:forall j,(j<length text)%nat -> ~(frame<=o+Z.of_nat j<frame+320))
 (rows_apart:base+40*n<=frame \/ frame+320<=base).
Local Notation pol:=(destination frame).

Local Lemma write_ok x : frame<=x<frame+320 -> writable pol x=true.
Proof. apply Permissions.within_spec. Qed.
Local Lemma outside x : ~(frame<=x<frame+320) -> writable pol x=false.
Proof. intro X;destruct (writable pol x) eqn:E;[apply Permissions.within_spec in E;lia|reflexivity]. Qed.
Local Lemma ro j : (j<length text)%nat -> writable pol (o+Z.of_nat j)=false.
Proof. intro J;apply outside,text_apart,J. Qed.

(* The registers the loop reads at the head of iteration [j]. *)
Definition held j c := reg c RBX=frame /\ reg c RCX=40*Z.of_nat j /\
 reg c RSI=source base n j /\ reg c RDI=last base n.
Definition kept (c t:state) := forall r,r<>RAX -> r<>RCX -> r<>RSI -> reg t r=reg c r.

Lemma iteration c j : (j<8)%nat -> loaded c o text -> rip c=w64(o+639) -> held j c ->
 exists t,G.run perm pol 10 c=Some t /\ rip t=w64(o+(if (S j=?8)%nat then 679 else 639)) /\
 held (S j) t /\ kept c t /\
 (forall k,0<=k<40 -> byte t (frame+40*Z.of_nat j+k)=byte c (source base n j+k)) /\
 (forall x,x<frame+40*Z.of_nat j \/ frame+40*Z.of_nat j+40<=x -> byte t x=byte c x).
Proof.
 intros J Map PC (BX & CX & SI & DI);pose proof write_ok as Store.
 assert (Next:(if source base n j<?last base n then w64(source base n j+40) else source base n j)=
   source base n (S j)).
 { unfold source,last;rewrite Nat2Z.inj_succ;destruct (Z.ltb_spec (base+40*Z.min (Z.of_nat j) (n-1)) (base+40*(n-1)));
   [rewrite w64_small by lia|];lia. }
 assert (A:base<=source base n j /\ source base n j+40<=base+40*n) by (unfold source;lia).
 assert (E:base<=last base n /\ last base n+40<=base+40*n) by (unfold last;lia).
 unfold held,kept.
 symbolic Map fit ro fetch_ok code.
 - destruct (Nat.eqb_spec (S j) 8);sym_decide;f_equal;lia.
 - rewrite Next;apply w64_small;unfold source;lia.
 - intros r AX CX' SI';sym_eval;reflexivity.
 - intros k K;destruct (Z_lt_ge_dec k 32);sym_eval;f_equal;lia.
 - intros x X;sym_eval;reflexivity.
Qed.

(* Rows [j] to 7 are copied by the remaining iterations. Bytes below row
   [j] and above the frame keep their values. *)
Lemma fill fuel : forall j c,(fuel+j=8)%nat -> loaded c o text ->
 rip c=w64(o+(if (j=?8)%nat then 679 else 639)) -> held j c ->
 exists t,G.run perm pol (10*fuel) c=Some t /\ rip t=w64(o+679) /\ held 8 t /\ kept c t /\
 (forall i k,(j<=i<8)%nat -> 0<=k<40 -> byte t (frame+40*Z.of_nat i+k)=byte c (source base n i+k)) /\
 (forall x,x<frame+40*Z.of_nat j \/ frame+320<=x -> byte t x=byte c x).
Proof.
 induction fuel as [|fuel IH];intros j c Left Map PC Held.
 - replace j with 8%nat in * by lia;exists c;split;[reflexivity|].
   split;[exact PC|split;[exact Held|split;[intros r _ _ _;reflexivity|split;[intros;lia|reflexivity]]]].
 - assert (J:(j<8)%nat) by lia;rewrite (proj2 (Nat.eqb_neq j 8) ltac:(lia)) in PC.
   replace (10*S fuel)%nat with (10+10*fuel)%nat by lia.
   destruct (iteration c j J Map PC Held) as (u & Run & At & Regs & Same & Row & Rest).
   destruct (IH (S j) u ltac:(lia) (run_loaded _ _ _ _ _ _ _ Run Map ro) At Regs)
     as (t & Tail & End & Final & Same' & Rows & Rest').
   exists t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run Tail)|].
   split;[exact End|split;[exact Final|split;[|split]]].
   + intros r AX CX SI;rewrite Same' by assumption;apply Same;assumption.
   + intros i k I K;destruct (Nat.eq_dec i j) as [->|Later].
     * rewrite Rest' by lia;apply Row,K.
     * rewrite Rows by lia;apply Rest;unfold source;lia.
   + intros x X;rewrite Rest' by lia;apply Rest;lia.
Qed.

(* From the loop head with RCX zero and RSI on the first row, eighty
   checked instructions reach the loop exit. The run needs read permission
   for the source rows only and stores only to the frame rows, which then
   hold the padded copy. A caller with a larger policy or more permissions
   applies [Permissions.run_weaken]. *)
Theorem copied c : loaded c o text -> rip c=w64(o+639) -> held 0 c ->
 exists t,G.run perm pol 80 c=Some t /\ rip t=w64(o+679) /\ held 8 t /\ kept c t /\
 (forall i k,(i<8)%nat -> 0<=k<40 -> byte t (frame+40*Z.of_nat i+k)=byte c (source base n i+k)) /\
 (forall x,~(frame<=x<frame+320) -> byte t x=byte c x).
Proof.
 intros Map PC Held;destruct (fill 8 0 c eq_refl Map PC Held) as (t & Run & End & Final & Same & Rows & _).
 exists t;split;[exact Run|split;[exact End|split;[exact Final|split;[exact Same|split]]]].
 - intros i k I K;apply Rows;[lia|exact K].
 - intros x X;exact (run_outside _ _ _ _ _ Run x (outside x X)).
Qed.
End Loop.
