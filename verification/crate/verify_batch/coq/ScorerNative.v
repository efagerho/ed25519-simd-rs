(* The ZIP-215 scorer on the core machine: a frame-pointer prologue that
   keeps the scatter arguments in callee-saved registers, the candidate
   call, the torsion call, and an epilogue that tail-calls scatter with the
   torsion mask restricted to lanes whose R decoded. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions Alignment.
From Ed25519Simd.Zip215 Require DecodedBytes CandidateBytes ScatterBytes.
From Ed25519Simd.Decode Require HelperBytes.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=Zip215.DecodedBytes.symbol_bytes.
Local Notation origin:=Zip215.DecodedBytes.address.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition prologue := Eval vm_compute in block 0 17.
Definition middle := Eval vm_compute in block 51 3.
Definition epilogue := Eval vm_compute in block 62 12.
Lemma blocks : decode_block 17 [(0,code)] 0=Some prologue /\ decode_block 3 [(0,code)] 51=Some middle /\
 decode_block 12 [(0,code)] 62=Some epilogue.
Proof. vm_compute;repeat split. Qed.
(* The 1280-byte product row below the six saved registers, 64-byte aligned. *)
Definition buffer top := top-48-(top-48) mod 64-1280.

Section Blocks.
Variables (perm:G.permissions) (pol:policy) (bias top:Z).
Local Notation o:=(bias+origin).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (frame:2000<=top /\ top+16<2^64)
 (stack_read:forall x,top-48<=x<top+8 -> G.readable perm x=true)
 (stack_write:forall x,buffer top-8<=x<top -> writable pol x=true)
 (targets:0<=bias+Zip215.CandidateBytes.address<2^64 /\ 0<=bias+Decode.HelperBytes.address<2^64 /\
   0<=bias+Zip215.ScatterBytes.address<2^64).

Lemma entered c : loaded c o code -> rip c=w64 o -> reg c RSP=top ->
 exists t,G.run perm pol 17 c=Some t /\ rip t=bias+Zip215.CandidateBytes.address /\ reg t RSP=buffer top-8 /\
 load 8 t (buffer top-8)=o+51 /\ reg t RDI=buffer top /\ reg t RSI=reg c RDI /\ reg t RBP=top-8 /\
 reg t RBX=reg c RSI /\ reg t R12=reg c RDX mod 256 /\ reg t R13=reg c RCX /\ reg t R14=reg c R8 /\ reg t R15=reg c R9 /\
 load 8 t (top-8)=reg c RBP /\ load 8 t (top-16)=reg c RBX /\ load 8 t (top-24)=reg c R12 /\
 load 8 t (top-32)=reg c R13 /\ load 8 t (top-40)=reg c R14 /\ load 8 t (top-48)=reg c R15 /\
 (forall x,x<buffer top-8 \/ buffer top<=x<top-48 \/ top<=x -> byte t x=byte c x).
Proof using All.
 intros Map PC SP;assert (Len:Z.of_nat(length code)=93) by reflexivity.
 assert (PC0:rip c=w64(o+0)) by (rewrite Z.add_0_r;exact PC).
 pose proof (Z.mod_pos_bound (top-48) 64 ltac:(lia)) as Pad;unfold buffer in *.
 assert (W:origin-144=Zip215.CandidateBytes.address) by reflexivity.
 symbolic Map fit ro fetch (proj1 blocks).
 all: try solve [replace (o + -144) with (bias+Zip215.CandidateBytes.address) by (rewrite <-W;ring);rewrite w64_small by lia;reflexivity].
 all: try solve [rewrite load_stored_same;apply w64_small;lia].
 all: try solve [intros x X;sym_eval;reflexivity].
Qed.

Lemma torsion_call c : loaded c o code -> rip c=w64(o+51) -> reg c RSP=buffer top ->
 exists t,G.run perm pol 3 c=Some t /\ rip t=bias+Decode.HelperBytes.address /\ reg t RSP=buffer top-8 /\
 load 8 t (buffer top-8)=o+62 /\ reg t RDI=buffer top /\ reg t RSI=reg c RBX /\
 (forall g,g<>RSP -> g<>RDI -> g<>RSI -> reg t g=reg c g) /\
 (forall x,x<buffer top-8 \/ buffer top<=x -> byte t x=byte c x).
Proof using All.
 intros Map PC SP;assert (Len:Z.of_nat(length code)=93) by reflexivity.
 pose proof (Z.mod_pos_bound (top-48) 64 ltac:(lia)) as Pad;unfold buffer in *.
 assert (W:origin+62-18638=Decode.HelperBytes.address) by reflexivity.
 symbolic Map fit ro fetch (proj1(proj2 blocks)).
 all: try solve [replace (o+62+ -18638) with (bias+Decode.HelperBytes.address) by (rewrite <-W;ring);rewrite w64_small by lia;reflexivity].
 all: try solve [replace (o + -18576) with (bias+Decode.HelperBytes.address) by (rewrite <-W;ring);rewrite w64_small by lia;reflexivity].
 all: try solve [rewrite load_stored_same;apply w64_small;lia].
 all: try solve [intros g A B C;sym_eval;reflexivity].
 all: try solve [intros x X;sym_eval;reflexivity].
Qed.

Lemma tail c : loaded c o code -> rip c=w64(o+62) -> reg c RBP=top-8 ->
 exists t,G.run perm pol 12 c=Some t /\ rip t=bias+Zip215.ScatterBytes.address /\ reg t RSP=top /\
 reg t RAX=Z.land (reg c RAX) (reg c R12) mod 2^32 /\ reg t RDI=reg c R13 /\ reg t RSI=reg c R14 /\ reg t RDX=reg c R15 /\
 reg t RBP=load 8 c (top-8) /\ reg t RBX=load 8 c (top-16) /\ reg t R12=load 8 c (top-24) /\
 reg t R13=load 8 c (top-32) /\ reg t R14=load 8 c (top-40) /\ reg t R15=load 8 c (top-48) /\
 (forall x,byte t x=byte c x).
Proof using All.
 intros Map PC BP;assert (Len:Z.of_nat(length code)=93) by reflexivity.
 assert (W:origin+93-157=Zip215.ScatterBytes.address) by reflexivity.
 symbolic Map fit ro fetch (proj2(proj2 blocks)).
 all: try solve [replace (o+93+ -157) with (bias+Zip215.ScatterBytes.address) by (rewrite <-W;ring);rewrite w64_small by lia;reflexivity].
 all: try solve [replace (o + -64) with (bias+Zip215.ScatterBytes.address) by (rewrite <-W;ring);rewrite w64_small by lia;reflexivity].
 all: try solve [intros x;sym_eval;reflexivity].
Qed.
End Blocks.
