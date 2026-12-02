From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Basics Permissions.
From Machine Require Import sym.assembly.Instructions sym.regions.WordBounds sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Image Rows Scatter.
Import ListNotations. Local Open Scope Z_scope.

Definition sp e := reg e RSP.
Definition output e := reg e RDX.
Definition scratch e := reg e RCX.
Definition span a n x := a<=x<a+n.
Definition writable e x := span (sp e-16384) 16384 x \/ span (scratch e) 25344 x \/
 span (output e) (Z.of_nat(count e)) x.

Definition store_policy e := State.Policy (fun x =>
  Permissions.within (sp e-16384) 16384 x || Permissions.within (scratch e) 25344 x ||
  Permissions.within (output e) (Z.of_nat(count e)) x).
Lemma store_policy_spec e x : State.writable (store_policy e) x=true <-> writable e x.
Proof.
 unfold writable,span,store_policy,Permissions.within;cbn [State.writable].
 rewrite !orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt. tauto.
Qed.

(* The root caller owns 960 local bytes plus five saved qwords. Nested
   component calls expose live buffers at their ABI and a private stack.
   Model all other bytes in those writable regions as arbitrary. *)
Record placement e : Prop := {
  stack_ok : fits64 (sp e-16384) 16393 /\ sp e mod 16=8;
  scratch_ok : fits64 (scratch e) 25344 /\ scratch e mod 64=0;
  out_ok : fits64 (output e) (Z.of_nat(count e));
  scratch_stack : disjoint (scratch e) 25344 (sp e-16384) 16392;
  out_stack : disjoint (output e) (Z.of_nat(count e)) (sp e-16384) 16392;
  out_scratch : disjoint (output e) (Z.of_nat(count e)) (scratch e) 25344
}.

(* Canonical reads have their architectural widths. *)
Lemma reg_range e g : 0<=reg e g<2^64.
Proof. apply Basics.w64_range. Qed.
Lemma byte_bound e : byte_memory (byte e).
Proof. intro x;apply Z.mod_pos_bound;lia. Qed.

Definition preserved (outside:Z->Prop) (before after:Z->Z) := forall x, outside x -> after x=before x.
Lemma preserved_read n outside before after a : preserved outside before after ->
 (forall k,0<=k<Z.of_nat n -> outside(a+k)) -> read_le n after a=read_le n before a.
Proof. intros P K;apply Basics.read_le_ext;intros k R;apply P,K,R. Qed.

(* PUSH order of the caller's saved registers below the return address. *)
Fixpoint spill (rs:nat->Z) m top (regs:list nat) := match regs with
 | []=>m | r::rest=>spill rs (State.write_mem m (top-8) 8 (Bits.byte_of (rs r))) (top-8) rest end.
Lemma outside_spill rs m top xs x : x<top-8*Z.of_nat(length xs) \/ top<=x ->
 spill rs m top xs x=m x.
Proof.
 revert m top;induction xs as [|r xs IH];intros m top X;[reflexivity|].
 cbn [length] in X;rewrite Nat2Z.inj_succ in X. cbn [spill].
 rewrite IH by lia. apply write_outside;lia.
Qed.
Lemma spilled_word rs m top xs i r : (forall r,word64 (rs r)) ->
 nth_error xs i=Some r ->
 read_word (spill rs m top xs) (top-8*(1+Z.of_nat i))=rs r.
Proof.
 revert m top i;induction xs as [|a xs IH];intros m top [|i] W N;try discriminate.
 - injection N as ->;cbn [spill]. replace (top-8*(1+Z.of_nat 0)) with (top-8) by ring.
   apply read_word_exact;[apply W|]. intros k K;rewrite outside_spill by lia.
   rewrite write_at by lia;reflexivity.
 - cbn [spill];replace (top-8*(1+Z.of_nat(S i))) with ((top-8)-8*(1+Z.of_nat i)) by lia.
   apply IH;assumption.
Qed.
Definition saved_memory e := spill (fun r=>reg e (gpr_nat r)) (byte e) (sp e) saved.
Lemma saved_word e i r : nth_error saved i=Some r ->
 read_word (saved_memory e) (sp e-8*(1+Z.of_nat i))=reg e (gpr_nat r).
Proof. apply spilled_word;intro;apply reg_range. Qed.
