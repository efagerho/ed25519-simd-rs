(* The entry of the batch wrapper, on the core machine.

   An empty batch sets EAX to one and returns. Otherwise the wrapper saves
   five registers, allocates its 960-byte frame, keeps the arguments in
   callee-saved registers, stores R8 and R9 in the frame and reaches Choose. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.VerifyBatch Require Image.
Import ListNotations. Local Open Scope Z_scope.

Definition block n off : list instruction :=
 match decode_block n [(0,Image.local_code)] off with Some ops=>ops | None=>[] end.
Definition guard_code := Eval vm_compute in block 2 0.
Definition setup_code := Eval vm_compute in block 13 9.
Definition empty_code := Eval vm_compute in block 2 604.
Record bound text : Prop := Bound {
 at_guard : decode_block 2 [(0,text)] 0=Some guard_code;
 at_setup : decode_block 13 [(0,text)] 9=Some setup_code;
 at_empty : decode_block 2 [(0,text)] 604=Some empty_code
}.
Lemma linked pc address text : Image.matches pc address text -> bound text.
Proof. intros [<- _];split;reflexivity. Qed.

Section Entry.
Variables (perm:G.permissions) (pol:policy) (o:Z) (text:list Z) (sp:Z).
Hypotheses (code:bound text) (fit:0<=o /\ o+Z.of_nat(length text)<=2^64)
 (ro:forall j,(j<length text)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch_ok:forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true).

Theorem empty c : 0<=sp /\ sp+8<2^64 -> loaded c o text -> rip c=w64 o -> reg c RSI=0 -> reg c RSP=sp ->
 (forall x,sp<=x<sp+8 -> G.readable perm x=true) ->
 exists t,G.run perm pol 4 c=Some t /\ rip t=load 8 c sp /\ reg t RSP=sp+8 /\ reg t RAX=1 /\
 (forall r,r<>RAX -> r<>RSP -> reg t r=reg c r) /\ forall x,byte t x=byte c x.
Proof.
 intros Fit Map PC SI SP Ret;change 4%nat with (2+2)%nat.
 symbolic_then Map fit ro fetch_ok (at_guard _ code).
 intros Run1 Map1.
 symbolic Map1 fit ro fetch_ok (at_empty _ code).
 all: try (intros r;intros;sym_eval;reflexivity).
 all: try (intros x;sym_eval;reflexivity).
Qed.

Hypotheses (stack_fit:1000<=sp /\ sp+8<2^64) (write_saved:forall x,sp-40<=x<sp -> writable pol x=true)
 (write_tables:forall x,sp-64<=x<sp-48 -> writable pol x=true).

(* Registers the prologue keeps. *)
Definition kept c t := forall r,r<>RBX -> r<>R12 -> r<>R13 -> r<>R14 -> r<>R15 -> r<>RSP -> reg t r=reg c r.

Theorem prologue c : loaded c o text -> rip c=w64 o -> reg c RSI<>0 -> reg c RSP=sp ->
 exists t,G.run perm pol 15 c=Some t /\ rip t=w64(o+56) /\ reg t RSP=sp-1000 /\
 reg t RBX=reg c RDI /\ reg t R12=reg c RSI /\ reg t R13=reg c RSI /\ reg t R14=reg c RDX /\ reg t R15=reg c RCX /\
 load 8 t (sp-8)=reg c RBX /\ load 8 t (sp-16)=reg c R12 /\ load 8 t (sp-24)=reg c R13 /\
 load 8 t (sp-32)=reg c R14 /\ load 8 t (sp-40)=reg c R15 /\
 load 8 t (sp-64)=reg c R8 /\ load 8 t (sp-56)=reg c R9 /\ kept c t /\
 (forall x,x<sp-64 \/ sp-48<=x<sp-40 \/ sp<=x -> byte t x=byte c x).
Proof.
 intros Map PC SI SP;change 15%nat with (2+13)%nat.
 assert (S0:reg c RSI mod 2^64<>0) by (rewrite Z.mod_small by apply w64_range;exact SI).
 symbolic_then Map fit ro fetch_ok (at_guard _ code).
 intros Run1 Map1.
 symbolic Map1 fit ro fetch_ok (at_setup _ code).
 all: try (intros r;intros;sym_eval;reflexivity).
 all: try (intros x X;sym_eval;reflexivity).
 - replace (sp-64) with (sp-1000+936) by ring;sym_eval;reflexivity.
 - replace (sp-56) with (sp-1000+944) by ring;sym_eval;reflexivity.
Qed.
End Entry.
