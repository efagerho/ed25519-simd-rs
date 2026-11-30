(* Run the two call sites in each linked candidate wrapper. The input
   record supplies three different pointers in adjacent eight-byte slots. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Import Bits State.
From Machine.core Require Access.
From Machine.core.theory Require BlockAccess ImageMemory.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require ScoreStart.
Import ListNotations. Local Open Scope Z_scope.

Section Candidate.
Variable pol:Equations.policy.
Local Notation pc:=(ScoreStart.candidate pol).
Local Notation inputs:=(pc+4096).
Local Notation stack:=(pc+8192).
Definition image:=[(pc,ScoreStart.candidate_code pol)].
Definition operand_bytes x:=byte_of (100+(x-inputs-64)/8) ((x-inputs-64) mod 8).
Definition entry off:=State.State (pc+off)
 (fun r=>match r with State.RSI | State.R12=>inputs | State.RSP=>stack | _=>0 end)
 (fun _ _=>0) (fun _ _=>false) None None (ImageMemory.contents image operand_bytes).
Definition access lo hi:=Access.Permissions (BlockAccess.image_byte 0 image)
 (fun x=>(inputs+lo<=?x)&&(x<?inputs+hi)).
Definition writes:=State.Policy (fun x=>(stack-544<=?x)&&(x<?stack)).
Definition digest bytes:=Access.run (access 80 (80+bytes)) writes 8 (entry 0).
Definition ladder hole:=Access.run (Access.Permissions (BlockAccess.image_byte 0 image)
 (fun x=>Access.readable (access 64 80) x && negb (x=?inputs+hole))) writes 7 (entry 29).
End Candidate.

Example digest_handoff pol:
 (match digest pol 8 with Some t=>(State.rip t=?Radix16.LinkedBytes.wrapper_pc) &&
   (State.reg t State.RSI=?102) | None=>false end)=true /\ digest pol 7=None.
Proof. destruct pol;vm_compute;auto. Qed.

Example ladder_handoff pol:
 (match ladder pol 80 with Some t=>(State.rip t=?FullLadder.LinkedBytes.entry_pc) &&
   (State.reg t State.RDX=?100) && (State.reg t State.RCX=?101) &&
   (State.reg t State.R9=?match pol with Zip215=>1 end)
   | None=>false end)=true /\ ladder pol 71=None /\ ladder pol 79=None.
Proof. destruct pol;vm_compute;auto. Qed.
