(* The deferred ladder's prologue up to the first staging call: the frame
   pointer, the five callee-saved registers, R8 and R9 at RBP-48 and RBP-56,
   the aligned staging frame, and the call with pair index 31. Compiled as
   FullLadder.EntryNative. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions Alignment.
From Ed25519Simd.FullLadder Require LinkedBytes.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=LinkedBytes.symbol_bytes.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition prologue := Eval vm_compute in block 0 18.
Lemma prologue_block : decode_block 18 [(0,code)] 0=Some prologue.
Proof. vm_compute;reflexivity. Qed.
Lemma stage_offset : LinkedBytes.entry_pc+54-2822=LinkedBytes.stage_pc.
Proof. vm_compute;reflexivity. Qed.
Definition base top:=top-64-top mod 64-3520.

Section Entry.
Variables (slide top:Z) (perm:G.permissions) (pol:policy).
Local Notation o:=(slide+LinkedBytes.entry_pc).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (text:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (stack:5032<=top<2^64) (stage:0<=slide+LinkedBytes.stage_pc<2^64)
 (frame:forall x,top-5032<=x<top -> writable pol x=true).

Theorem entered c : loaded c o code -> rip c=w64(o+0) -> reg c RSP=top ->
 exists t,G.run perm pol 18 c=Some t /\ rip t=w64(slide+LinkedBytes.stage_pc) /\
  reg t RSP=base top-8 /\ reg t RDI=base top /\ reg t RBP=top-8 /\ reg t RBX=reg c RDI /\ reg t R12=reg c RSI /\
  reg t R13=reg c RDX /\ reg t R14=reg c RCX /\ reg t R9=31 /\ reg t RSI=reg c RSI /\ reg t RDX=reg c RDX /\
  reg t RCX=reg c RCX /\ reg t R8=reg c R8 /\ reg t R15=reg c R15 /\
  load 8 t (base top-8)=o+54 /\ load 8 t (top-56)=reg c R8 /\ load 8 t (top-64)=reg c R9 /\
  load 8 t (top-8)=reg c RBP /\ load 8 t (top-16)=reg c RBX /\ load 8 t (top-24)=reg c R12 /\
  load 8 t (top-32)=reg c R13 /\ load 8 t (top-40)=reg c R14 /\ load 8 t (top-48)=reg c R15 /\
  (forall x,~(top-64<=x<top) -> ~(base top-8<=x<base top) -> byte t x=byte c x).
Proof.
 intros Map PC SP;unfold base;pose proof (Z.mod_pos_bound top 64 ltac:(lia)).
 assert (M:(top-64) mod 64=top mod 64) by (replace (top-64) with (top+(-1)*64) by ring;apply Z.mod_add;lia).
 assert (Len:Z.of_nat(length code)=885) by reflexivity.
 symbolic Map fit ro text prologue_block.
 - pose proof stage_offset;rewrite w64_small;lia.
 - rewrite M,load_stored_same;apply w64_small;lia.
 - intros x X Y;sym_eval;reflexivity.
Qed.
End Entry.
