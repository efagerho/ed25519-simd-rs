(* A frame-pointer epilogue in linked code. POP obtains the saved frame
   pointer from [RBP] and RET obtains the caller address from [RBP+8]. *)
From Coq Require Import ZArith List Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Memory Reads Program Access.
Import ListNotations. Local Open Scope Z_scope.
Module Guard := Machine.core.Access.

Definition epilogue := [MOVrr W64 RSP RBP;POP RBP;VZEROUPPER;RET].
Definition returned s t :=
 let bp:=reg s RBP in
 rip t=load 8 s (bp+8) /\ reg t RSP=w64(bp+16) /\ reg t RBP=load 8 s bp /\
 (forall g,g<>RSP -> g<>RBP -> reg t g=reg s g) /\ mem t=mem s.

Theorem linked code origin off s :
 let bytes:=flat_map encode epilogue in
 (off+length bytes<=length code)%nat -> firstn (length bytes) (skipn off code)=bytes ->
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat off) -> reg s RBP+16<=2^64 ->
 exists t,Guard.run (Guard.Permissions (within origin (Z.of_nat(length code))) (within (reg s RBP) 16))
   (Policy (fun _=>false)) 4 s=Some t /\ returned s t.
Proof.
 intros bytes Room Image Map Lo Hi PC Fit.
 set (a:=origin+Z.of_nat off) in *. set (bp:=reg s RBP) in *.
 assert (B:0<=bp<2^64) by apply w64_range.
 set (u:=with_pc (set_reg s RSP (trunc 64 bp)) (a+3)).
 assert (SP:reg u RSP=bp).
 { unfold u;autorewrite with reads;rewrite reg_set_reg_same;change (w64(w64 bp)=bp).
   rewrite w64_idem;apply w64_small,B. }
 set (v:=with_pc (set_reg (set_reg u RSP (w64(reg u RSP+8))) RBP (load 8 u (reg u RSP))) (a+3+1)).
 assert (Top:reg v RSP=bp+8).
 { unfold v;autorewrite with reads;rewrite reg_set_reg_other by discriminate.
   rewrite reg_set_reg_same,SP,w64_idem;apply w64_small;lia. }
 set (z:=match exec open VZEROUPPER (a+3+1+3) v with Some z=>z|None=>v end).
 assert (Zsp:reg z RSP=bp+8) by exact Top.
 set (t:=with_pc (set_reg z RSP (w64(reg z RSP+8))) (load 8 z (reg z RSP))).
 set (writes:=Policy (fun _:Z=>false)).
 assert (Path:checked_path (within bp 16) writes a epilogue s t).
 { eapply next_instruction with (u:=u);[exact PC|intros x n []|reflexivity|].
   eapply next_instruction with (u:=v);[reflexivity| |reflexivity|].
   - intros x n [[= <- <-]|[]];cbn beta. rewrite SP;apply span_within;lia.
   - eapply next_instruction with (u:=z);[reflexivity|intros x n []|reflexivity|].
     eapply next_instruction with (u:=t);[reflexivity| |reflexivity|constructor].
     intros x n [[= <- <-]|[]];rewrite Zsp;apply span_within;lia. }
 exists t;split;[eapply (path_in_image _ _ _ _ _ _ _ _ Path);[reflexivity|exact Room|exact Image|exact Map|exact Lo|exact Hi|reflexivity]|].
 unfold returned;fold bp;unfold t;rewrite rip_with_pc,Zsp;autorewrite with reads.
 assert (M:mem z=mem s) by reflexivity.
 split;[rewrite (load_mem_eq _ _ _ _ M);apply w64_small,load8_range|].
 split;[rewrite reg_set_reg_same,w64_idem;f_equal;ring|].
 split.
 - rewrite reg_set_reg_other by discriminate. change (reg v RBP=load 8 s bp). unfold v;rewrite reg_with_pc,reg_set_reg_same,SP,(load_mem_eq _ u s _ eq_refl).
   apply w64_small,load8_range.
 - split;[|reflexivity]. intros g N K;rewrite reg_with_pc,reg_set_reg_other by congruence.
   change (reg v g=reg s g). unfold v,u;autorewrite with reads;repeat rewrite reg_set_reg_other by congruence.
   autorewrite with reads;rewrite reg_set_reg_other by congruence;reflexivity.
Qed.
