(* SysV frame prefix with a 64-byte-aligned spill area. The only memory
   access is the PUSH of the caller's RBP. *)
From Coq Require Import ZArith List Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions.
Import ListNotations. Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.

Definition prologue size := [PUSH RBP;MOVrr W64 RBP RSP;ALUri And W64 RSP (-64) Imm8;
                            ALUri Sub W64 RSP size Imm32].
Definition slot s:=w64(reg s RSP-8).
Definition aligned s:=w64(Z.land (slot s) (-64)).
Definition allocated size s t :=
 reg t RBP=slot s /\ reg t RSP=w64(aligned s-size) /\
 (forall r,r<>RBP -> r<>RSP -> reg t r=reg s r) /\
 (forall a,byte t a=write_mem (byte s) (slot s) 8 (byte_of (reg s RBP)) a) /\
 (forall z j,lane t z j=lane s z j) /\ forall k j,kbit t k j=kbit s k j.

Theorem enter code addr off size pol s :
 encoded_at code off (prologue size) -> loaded s addr code ->
 0<=addr -> addr+Z.of_nat(length code)<=2^64 ->
 (forall x,addr<=x<addr+Z.of_nat(length code) -> writable pol x=false) ->
 rip s=w64(addr+Z.of_nat off) -> State.permitted pol (slot s) 8=true ->
 exists t,Guard.run (Guard.Permissions (within addr (Z.of_nat(length code))) (fun _=>false))
   pol 4 s=Some t /\ rip t=w64(addr+Z.of_nat off+15) /\ allocated size s t.
Proof.
 intros [Room [Bytes Valid]] Map Lo Hi Text PC Stack.
 set (a:=addr+Z.of_nat off) in *.
 set (u:=with_pc (set_reg (with_mem s (write_mem (mem s) (slot s) 8 (byte_of (reg s RBP))))
   RSP (slot s)) (a+1)).
 set (v:=with_pc (set_reg u RBP (slot s)) (a+1+3)).
 assert (SP:reg u RSP=slot s) by (change (w64(slot s)=slot s);apply w64_idem).
 assert (BP:reg v RBP=slot s) by (change (w64(slot s)=slot s);apply w64_idem).
 assert (VP:reg v RSP=slot s) by exact SP.
 set (w:=with_pc (set_flags (set_reg v RSP (aligned s)) (Some(aligned s=?0)) (Some false)) (a+1+3+4)).
 set (n:=w64 size);set (base:=w64(aligned s-n)).
 set (t:=with_pc (set_flags (set_reg w RSP base) (Some(base=?0)) (Some(aligned s<?n))) (a+1+3+4+7)).
 assert (WP:reg w RSP=aligned s) by (change (w64(aligned s)=aligned s);apply w64_idem).
 assert (Body:checked_path (fun _=>false) pol a (prologue size) s t).
 { eapply next_instruction with (u:=u);[exact PC|intros x k []| |].
   - cbn [exec];unfold store;fold (slot s);rewrite Stack;reflexivity.
   - eapply next_instruction with (u:=v);[reflexivity|intros x k []| |].
     + cbn [exec width_bits];rewrite SP;change (Some(with_pc (set_reg u RBP (w64(slot s))) (a+1+3))=Some v).
       assert (E:w64(slot s)=slot s) by apply w64_idem;now rewrite E.
     + eapply next_instruction with (u:=w);[reflexivity|intros x k []| |].
       * cbn [exec alu_result writes_result width_bits];rewrite VP;reflexivity.
       * eapply next_instruction with (u:=t);[reflexivity|intros x k []| |constructor].
         cbn [exec alu_result writes_result width_bits];rewrite WP.
         change (Some(with_pc (set_flags (set_reg w RSP (w64(w64(aligned s)-n)))
          (Some(w64(w64(aligned s)-n)=?0)) (Some(w64(aligned s)<?n))) (a+1+3+4+7))=Some t).
         assert (E:w64(aligned s)=aligned s) by apply w64_idem;now rewrite E. }
 exists t;split;[exact (path_in_image _ _ _ _ _ _ _ _ Body Valid Room Bytes Map Lo Hi Text)|].
 split;[change (w64(a+1+3+4+7)=w64(a+15));f_equal;ring|].
 unfold allocated;split;[exact BP|split].
 - change (w64 base=w64(aligned s-size));unfold base,n;rewrite w64_idem.
   unfold w64;apply Zminus_mod_idemp_r.
 - split;[intros r B S;destruct r;try contradiction;reflexivity|split;[|split;reflexivity]].
   intro x;change (write_mem (mem s) (slot s) 8 (byte_of (reg s RBP)) x mod 256=
     write_mem (byte s) (slot s) 8 (byte_of (reg s RBP)) x).
   unfold write_mem;destruct (_ && _)%bool;[unfold byte_of;apply Z.mod_mod;lia|reflexivity].
Qed.
