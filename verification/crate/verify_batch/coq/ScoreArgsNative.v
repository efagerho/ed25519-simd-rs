(* After SHA-512 returns, the batch wrapper moves the eligibility bytes,
   the R-validity byte and the base-table pointer out of the slots it then
   reuses for the candidate's input record, and calls the scorer. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Zip215 Require DecodedBytes.
From Ed25519Simd.VerifyBatch Require Image.
Import ListNotations. Local Open Scope Z_scope.

Definition callee:=Zip215.DecodedBytes.address.
Definition arguments := Eval vm_compute in
 match decode_block 14 [(0,Image.local_code)] 458 with Some ops=>ops | None=>[] end.
Definition call pc := arguments++[(5%nat,CALL (callee-(pc+539)))].
Definition bound pc text := decode_block 15 [(0,text)] 458=Some (call pc).

Section Arguments.
Variables (perm:G.permissions) (pol:policy) (bias pc f:Z) (text:list Z).
Local Notation o:=(bias+pc).
Hypotheses (code:bound pc text) (fit:0<=o /\ o+Z.of_nat(length text)<=2^64) (size:(539<length text)%nat)
 (ro:forall j,(j<length text)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (frame:8<=f /\ f+960<=2^64) (target:0<=bias+callee<2^64)
 (eligible:forall x,f+832<=x<f+840 -> G.readable perm x=true)
 (valid:G.readable perm (f+840)=true)
 (base:forall x,f+944<=x<f+952 -> G.readable perm x=true)
 (record:forall x,f+832<=x<f+864 -> writable pol x=true)
 (link:forall x,f-8<=x<f -> writable pol x=true).

Theorem called c : loaded c o text -> rip c=w64(o+458) -> reg c RSP=f ->
 exists t,G.run perm pol 15 c=Some t /\ rip t=bias+callee /\ reg t RSP=f-8 /\ load 8 t (f-8)=o+539 /\
 reg t RDI=f+768 /\ reg t RSI=w64(reg c R15+2304) /\ reg t RDX=byte c (f+840) /\ reg t RCX=f+856 /\
 reg t R8=reg c R14 /\ reg t R9=reg c R13 /\
 (forall g,g<>RSP -> g<>RAX -> g<>RDI -> g<>RSI -> g<>RDX -> g<>RCX -> g<>R8 -> g<>R9 -> reg t g=reg c g) /\
 load 8 t (f+832)=load 8 c (f+944) /\ load 8 t (f+840)=w64(reg c R15+512) /\ load 8 t (f+848)=f /\
 load 8 t (f+856)=load 8 c (f+832) /\
 (forall x,x<f-8 \/ f<=x<f+832 \/ f+864<=x -> byte t x=byte c x).
Proof using All.
 intros Map PC SP.
 assert (Valid:forall x,f+840<=x<f+841 -> G.readable perm x=true) by (intros x X;replace x with (f+840) by lia;exact valid).
 symbolic Map fit ro fetch code.
 - apply w64_small;unfold byte;pose proof (Z.mod_pos_bound (mem c (f+840)) 256 ltac:(lia));lia.
 - intros g A B C D E F G H;sym_eval;reflexivity.
 - intros x X;sym_eval;reflexivity.
Qed.
End Arguments.
