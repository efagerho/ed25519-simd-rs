(* The eighth pass branches to the epilogue: LEA, six POPs, VZEROUPPER and
   RET. The saved slots and the return word are its only data reads. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.KeyTable Require ObjectBytes.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=ObjectBytes.symbol_bytes.
Definition permissions bias top:=G.Permissions (Permissions.within (bias+ObjectBytes.address) (Z.of_nat(length code)))
  (Permissions.within (top-48) 56).
Definition last : list instruction := Eval vm_compute in
 match decode_block 2 [(0,code)] 1947 with Some ops=>ops | None=>[] end.
Definition epilogue : list instruction := Eval vm_compute in
 match decode_block 9 [(0,code)] 1982 with Some ops=>ops | None=>[] end.
Lemma blocks : decode_block 2 [(0,code)] 1947=Some last /\ decode_block 9 [(0,code)] 1982=Some epilogue.
Proof. vm_compute;split;reflexivity. Qed.

Section Return.
Variables (bias top:Z) (perm:G.permissions) (pol:policy).
Local Notation o:=(bias+ObjectBytes.address).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false) (frame:48<=top /\ top+8<=2^64)
 (text:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (slots:forall x,top-48<=x<top+8 -> G.readable perm x=true).

Theorem returned c : loaded c o code -> rip c=w64(o+1947) -> reg c R15=8 -> reg c RBP=top-8 ->
 exists t,G.run perm pol 11 c=Some t /\ rip t=load 8 c top /\ reg t RSP=w64(top+8) /\
 reg t RBP=load 8 c (top-8) /\ reg t RBX=load 8 c (top-16) /\ reg t R12=load 8 c (top-24) /\
 reg t R13=load 8 c (top-32) /\ reg t R14=load 8 c (top-40) /\ reg t R15=load 8 c (top-48) /\
 forall x,byte t x=byte c x.
Proof.
 intros Map PC Digit BP.
 symbolic_then Map fit ro text (proj1 blocks).
 intros _ Map'.
 symbolic Map' fit ro text (proj2 blocks).
Qed.
End Return.
