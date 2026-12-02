(* The window decision of the batch wrapper on the core machine. After
   scatter returns, TEST EAX and TEST R12 choose between the staging loop
   and the epilogue, which restores five saved registers and returns. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.VerifyBatch Require Image.
Import ListNotations. Local Open Scope Z_scope.

Definition block off n : list instruction := match decode_block n [(0,Image.local_code)] off with Some ops=>ops | None=>[] end.
Definition jump := Eval vm_compute in block 535 1.
Definition status := Eval vm_compute in block 570 2.
Definition more := Eval vm_compute in block 574 2.
Definition epilogue := Eval vm_compute in block 583 7.
Definition bound text := decode_block 1 [(0,text)] 535=Some jump /\ decode_block 2 [(0,text)] 570=Some status /\
 decode_block 2 [(0,text)] 574=Some more /\ decode_block 7 [(0,text)] 583=Some epilogue.
Lemma linked pc address text : Image.matches pc address text -> bound text.
Proof. intros [<- _];repeat split. Qed.

Definition stopping c := (reg c RAX mod 2^32=?0) || (reg c R12=?0).
(* The registers the epilogue restores, from the five slots below [top]. *)
Definition restored c t top := rip t=load 8 c top /\ reg t RSP=top+8 /\
 reg t RBX=load 8 c (top-8) /\ reg t R12=load 8 c (top-16) /\ reg t R13=load 8 c (top-24) /\
 reg t R14=load 8 c (top-32) /\ reg t R15=load 8 c (top-40).

Section Exit.
Variables (perm:G.permissions) (pol:policy) (o top:Z) (text:list Z).
Hypotheses (code:bound text) (fit:0<=o /\ o+Z.of_nat(length text)<=2^64)
 (ro:forall j,(j<length text)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (frame:1000<=top /\ top+8<2^64)
 (slots:forall x,top-40<=x<top+8 -> G.readable perm x=true).

Theorem leave c : loaded c o text -> rip c=w64(o+570) -> reg c RSP=top-1000 ->
 exists n t,G.run perm pol n c=Some t /\ (forall x,byte t x=byte c x) /\ reg t RAX=reg c RAX /\ reg t RBP=reg c RBP /\
 if stopping c then restored c t top else
 rip t=w64(o+56) /\ cf t=Some false /\ forall r,reg t r=reg c r.
Proof.
 intros Map PC SP;unfold stopping,restored.
 destruct (Z.eqb_spec (reg c RAX mod 2^32) 0) as [Zero|Live];cbn [orb].
 - exists (2+7)%nat;symbolic_then Map fit ro fetch (proj1(proj2 code)).
   intros _ M;symbolic M fit ro fetch (proj2(proj2(proj2 code))).
 - destruct (Z.eqb_spec (reg c R12) 0) as [Empty|More];cbn [orb].
   + exists (2+(2+7))%nat;symbolic_then Map fit ro fetch (proj1(proj2 code)).
     intros _ M;symbolic_then M fit ro fetch (proj1(proj2(proj2 code))).
     intros _ M';symbolic M' fit ro fetch (proj2(proj2(proj2 code))).
   + exists (2+2)%nat;symbolic_then Map fit ro fetch (proj1(proj2 code)).
     intros _ M;symbolic M fit ro fetch (proj1(proj2(proj2 code))).
Qed.

(* A scored window returns from scatter to the JMP before the status test. *)
Theorem scored c : loaded c o text -> rip c=w64(o+535) -> reg c RSP=top-1000 ->
 exists n t,G.run perm pol n c=Some t /\ (forall x,byte t x=byte c x) /\ reg t RAX=reg c RAX /\ reg t RBP=reg c RBP /\
 if stopping c then restored c t top else
 rip t=w64(o+56) /\ cf t=Some false /\ forall r,reg t r=reg c r.
Proof.
 intros Map PC SP;symbolic_on Map fit ro fetch (proj1 code).
 intros _ M;match goal with |- exists _ _,G.run _ _ _ ?u=Some _ /\ _=>rename u into j end.
 destruct (leave j M ltac:(sym_eval;reflexivity) ltac:(sym_eval;reflexivity)) as (n & t & Run & Same & AX & BP & Out).
 exists n,t;split;[exact Run|];unfold stopping,restored in *.
 assert (R:forall r,reg j r=reg c r) by (intros r;sym_eval;reflexivity).
 assert (B:forall x,load 8 j x=load 8 c x) by (intros x;sym_eval;reflexivity).
 rewrite !R,!B in *;split;[intros x;rewrite Same;sym_eval;reflexivity|split;[exact AX|split;[exact BP|]]].
 destruct (_ || _);[exact Out|destruct Out as (IP & CF & Regs);split;[exact IP|split;[exact CF|intros r;rewrite Regs;apply R]]].
Qed.
End Exit.
