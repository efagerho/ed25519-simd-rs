(* The batch wrapper resumes after preparation with EAX = 1. It zeroes the
   staged message length of every lane whose eligibility byte is zero,
   passes the frame, the staged encodings and the pointer and length rows
   to SHA-512 and calls it. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions.
From Ed25519Simd.Sha512Challenge Require ObjectBytes.
From Ed25519Simd.VerifyBatch Require Image.
Import ListNotations. Local Open Scope Z_scope.

Definition callee:=Sha512Challenge.ObjectBytes.address.
Definition block off n : list instruction := match decode_block n [(0,Image.local_code)] off with Some ops=>ops | None=>[] end.
Definition branch := Eval vm_compute in block 385 2.
Definition arguments := Eval vm_compute in block 393 9.
Definition call pc := arguments++[(5%nat,CALL (callee-(pc+458)))].
Definition bound pc text := decode_block 2 [(0,text)] 385=Some branch /\ decode_block 10 [(0,text)] 393=Some (call pc).

(* The length SHA reads for lane [j]: the staged length if the lane's
   eligibility byte is set, zero otherwise. *)
Definition masked_length c f j := if byte c (f+832+Z.of_nat j)=?0 then 0 else load 8 c (f+704+8*Z.of_nat j).

(* The operands of a masked qword load are the enabled lanes. *)
Lemma masked_spans read a (b:nat->bool) : (forall j,(j<8)%nat -> G.span_ok read (a+8*Z.of_nat j) 8=true) ->
 spans read (flat_map (fun j=>if b j then [(a+8*Z.of_nat j,8%nat)] else []) (seq 0 8)).
Proof.
 intros All;apply spans_spec;intros x n Member;apply in_flat_map in Member as (j & J & H).
 apply in_seq in J;destruct (b j);[destruct H as [E|[]];injection E as <- <-;apply All;lia|destruct H].
Qed.

(* [sym_eval] without deciding comparisons the context leaves open. *)
Ltac sym_values := repeat (progress (sym_eval_registers; sym_hyps; sym_clean; sym_eval_memory; sym_hyps; sym_clean)).

Section Dispatch.
Variables (perm:G.permissions) (pol:policy) (bias pc f:Z) (text:list Z).
Local Notation o:=(bias+pc).
Hypotheses (code:bound pc text) (fit:0<=o /\ o+Z.of_nat(length text)<=2^64) (size:(458<length text)%nat)
 (ro:forall j,(j<length text)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length text)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (frame:8<=f /\ f+840<=2^64) (target:0<=bias+callee<2^64)
 (flags:forall x,f+832<=x<f+840 -> G.readable perm x=true)
 (lengths:forall x,f+704<=x<f+768 -> G.readable perm x=true)
 (row:forall x,f+704<=x<f+768 -> writable pol x=true)
 (link:forall x,f-8<=x<f -> writable pol x=true).

Theorem dispatched c : loaded c o text -> rip c=w64(o+385) -> reg c RAX=1 -> reg c RSP=f ->
 exists t,G.run perm pol 12 c=Some t /\ rip t=bias+callee /\ reg t RSP=f-8 /\ load 8 t (f-8)=o+458 /\
 reg t RDI=f /\ reg t RSI=w64(reg c R15+256) /\ reg t RDX=reg c R15 /\ reg t RCX=f+640 /\ reg t R8=f+704 /\
 (forall g,g<>RSP -> g<>RDI -> g<>RSI -> g<>RDX -> g<>RCX -> g<>R8 -> reg t g=reg c g) /\
 (forall j,(j<8)%nat -> load 8 t (f+704+8*Z.of_nat j)=masked_length c f j) /\
 (forall x,x<f-8 \/ f<=x<f+704 \/ f+768<=x -> byte t x=byte c x).
Proof.
 intros Map PC AX SP.
 change 12%nat with (2+10)%nat;symbolic_then Map fit ro fetch (proj1 code).
 intros _ M;symbolic M fit ro fetch (proj2 code).
 - apply masked_spans;intros j J;apply (span_range _ (f+704) (f+768));[exact lengths|lia..].
 - intros g A B C D E F;sym_eval;reflexivity.
 - intros j J;sym_values;unfold masked,enabled,selected,masked_length;cbn [Nat.eqb orb];sym_values.
   rewrite (proj2 (Nat.ltb_lt j 64)),(proj2 (Nat.ltb_lt j 8)) by lia;cbn [andb].
   rewrite (w64_small (byte c _)) by (unfold byte;pose proof (Z.mod_pos_bound (mem c (f+832+Z.of_nat j)) 256 ltac:(lia));lia).
   destruct (byte c (f+832+Z.of_nat j)=?0);cbn [negb];[reflexivity|apply w64_vload].
 - intros x X;sym_eval;reflexivity.
Qed.
End Dispatch.
