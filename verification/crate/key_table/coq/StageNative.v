(* The first pass also stores its fifteen cache columns at RSP; every pass
   then takes the eight-table branch to the transpose. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.KeyTable Require ObjectBytes Image.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=ObjectBytes.symbol_bytes.

Definition block off n : list BlockWalk.instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition test := Eval vm_compute in block 622 2.
Definition store := Eval vm_compute in block 628 15.
Definition choose := Eval vm_compute in block 747 2.
Lemma blocks : decode_block 2 [(0,code)] 622=Some test /\ decode_block 15 [(0,code)] 628=Some store /\
 decode_block 2 [(0,code)] 747=Some choose.
Proof. vm_compute;repeat split. Qed.

Section Stage.
Variables (bias stage d:Z) (perm:G.permissions) (pol:policy).
Local Notation o:=(bias+ObjectBytes.address).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (text:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (digit:1<=d<=8) (aligned:stage mod 64=0) (buffer:0<=stage /\ stage+960<=2^64)
 (writes:forall x,stage<=x<stage+960 -> writable pol x=true).

(* The first pass also keeps its fifteen columns at RSP for the cached additions. *)
Theorem staged c : loaded c o code -> rip c=w64(o+622) -> reg c R15=d -> reg c RBX=8 -> reg c RSP=stage ->
 exists k t,G.run perm pol k c=Some t /\ rip t=w64(o+756) /\ (forall r,reg t r=reg c r) /\
 (forall z j,lane t z j=lane c z j) /\
 (d=1 -> forall i j,(i<15)%nat -> (j<8)%nat -> load 8 t (stage+64*Z.of_nat i+8*Z.of_nat j)=lane c (Image.reg_for i) j) /\
 (forall x,d<>1 \/ ~(stage<=x<stage+960) -> byte t x=byte c x).
Proof.
 intros Map PC D BX SP;assert (Len:Z.of_nat(length code)=2280) by reflexivity.
 destruct (Z.eq_dec d 1) as [One|More].
 - symbolic_on Map fit ro text (proj1 blocks).
   intros _ M1;symbolic_on M1 fit ro text (proj1 (proj2 blocks)).
   intros _ M2;exists 2%nat;symbolic M2 fit ro text (proj2 (proj2 blocks)).
   + intros _ i j I J;do 15 (destruct i as [|i];[
       match goal with |- context [stage+64*Z.of_nat ?n] =>
         let v:=eval vm_compute in (64*Z.of_nat n) in change (64*Z.of_nat n) with v end;
       rewrite ?Z.add_0_r;sym_eval;reflexivity|]);lia.
   + intros x [N|X];[contradiction|sym_eval;reflexivity].
 - symbolic_on Map fit ro text (proj1 blocks).
   intros _ M1;exists 2%nat;symbolic M1 fit ro text (proj2 (proj2 blocks)).
Qed.
End Stage.
