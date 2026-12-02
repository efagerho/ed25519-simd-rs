(* Reach the first length-vector load from the five SysV SHA arguments.
   R9 and R11 hold the message pointer and length arrays throughout the loop. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Memory Reads Program Permissions BlockWalk.
From Machine.core.theory Require Policy.
From Ed25519Simd.Sha512Challenge Require FrameEnter.
Import ListNotations. Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.
Definition arguments:=[MOVrr W64 R9 RCX;MOVrr W64 R11 R8].
Definition linked code:=encoded_at code 0 (FrameEnter.prologue 704) /\ encoded_at code 15 arguments.
Definition ready s t :=
 reg t RBP=FrameEnter.slot s /\ reg t RSP=w64(FrameEnter.aligned s-704) /\
 reg t R9=reg s RCX /\ reg t R11=reg s R8 /\
 (forall g,g<>RSP -> g<>RBP -> g<>R9 -> g<>R11 -> reg t g=reg s g) /\
 (forall a,byte t a=write_mem (byte s) (FrameEnter.slot s) 8 (byte_of(reg s RBP)) a) /\
 (forall z j,lane t z j=lane s z j) /\ forall k j,kbit t k j=kbit s k j.

Definition native code := forall base pol s, loaded s base code -> 0<=base ->
 base+Z.of_nat(length code)<=2^64 -> (forall x,base<=x<base+Z.of_nat(length code) -> writable pol x=false) ->
 rip s=w64 base -> State.permitted pol (FrameEnter.slot s) 8=true ->
 exists t,Guard.run (Guard.Permissions (within base (Z.of_nat(length code))) (fun _=>false)) pol 6 s=Some t /\
 rip t=w64(base+21) /\ ready s t.
Theorem setup code : linked code -> native code.
Proof.
 intros [Pro [Room [Bytes Good]]] base pol s Map Lo Hi Out At Stack.
 destruct (FrameEnter.enter code base 0 704 pol s Pro Map Lo Hi Out ltac:(now rewrite Z.add_0_r) Stack)
   as (u & Enter & PC & BP & SP & Rest & Mem & Vec & Masks).
 assert (U:loaded u base code).
 { intros i I;rewrite (Policy.run_confined _ _ _ _ (run_erases _ _ _ _ _ Enter) _
     (Out (base+Z.of_nat i) ltac:(lia)));apply Map,I. }
 set (a:=base+15). set (v:=with_pc (set_reg u R9 (trunc 64 (reg u RCX))) (a+3)).
 set (t:=with_pc (set_reg v R11 (trunc 64 (reg v R8))) (a+3+3)).
 assert (Path:checked_path (fun _=>false) pol a arguments u t).
 { eapply next_instruction with (u:=v);[unfold a;now rewrite Z.add_0_r in PC|intros x n []|reflexivity|].
   eapply next_instruction with (u:=t);[reflexivity|intros x n []|reflexivity|constructor]. }
 pose proof (path_in_image _ _ base code 15 _ _ _ Path Good Room Bytes U Lo Hi Out) as Move.
 exists t;split;[exact (run_append _ _ 4 2 _ _ _ Enter Move)|].
 split;[change (w64(a+3+3)=w64(base+21));unfold a;f_equal;ring|].
 unfold ready;split;[exact BP|split;[exact SP|]].
 assert (Same:forall r,w64(trunc 64 (reg u r))=reg u r)
   by (intro r;change (w64(w64(reg u r))=reg u r);rewrite w64_idem;apply w64_small,w64_range).
 split;[change (w64(trunc 64 (reg u RCX))=reg s RCX);rewrite Same;apply Rest;discriminate|].
 split;[change (w64(trunc 64 (reg u R8))=reg s R8);rewrite Same;apply Rest;discriminate|].
 split;[intros g B P X Y;destruct g;try contradiction;apply Rest;discriminate|exact (conj Mem (conj Vec Masks))].
Qed.
