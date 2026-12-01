(* The builder initializes all eight identity entries using only stores.
   ECX selects seven taken back edges and one exit to the first field pass. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Images Reads.
From Ed25519Simd.KeyTable Require ObjectBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=ObjectBytes.symbol_bytes.
Definition permissions bias:=BlockAccess.text_only (bias+ObjectBytes.address) code.
Definition ticks:=(16+(8*9+3))%nat.

Section Loop.
Variables (bias:Z) (writes:policy).
Local Notation o:=(bias+ObjectBytes.address).
Local Notation imgs:=[(ObjectBytes.address,code)].
Local Notation p:=(permissions bias).
Local Notation frag:=(BlockAccess.fragment p writes bias imgs).
Hypothesis ro:Images.readonly bias imgs writes.
Local Lemma executable : BlockAccess.executable (G.executable p) bias imgs.
Proof. intros a bs [E|[]] j J;injection E as <- <-;now apply BlockAccess.text_executable. Qed.
Local Definition inv n s:=rip s=Bits.w64(o+match n with O=>104|S _=>50 end) /\ reg s RCX=Z.of_nat n.
Local Ltac symbol := apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ ro executable (or_introl eq_refl));BlockAccess.decode_operands.
Local Ltac none := intros ? ? [].
Local Ltac keep := let P:=fresh in let E:=fresh in intros ? ? P E;BlockAccess.successful E;exact P.
Local Ltac pc := cbn [BlockAccess.checks];rewrite Reads.rip_with_pc;f_equal;cbn [Z.of_nat];ring.

Local Lemma setup : frag 16 (fun s=>rip s=Bits.w64(o+0) /\ reg s RDX=8) (inv 8).
Proof.
 symbol;do 14 (apply BlockAccess.invariant_cons;[intros ? _;none|keep|]).
 intros s D;split;[none|intros u Move].
 assert (Count:reg u RCX=8).
 { BlockAccess.successful Move;rewrite Reads.reg_with_pc,Reads.reg_set_reg_same;cbn [trunc width_bits];rewrite D;reflexivity. }
 split;[none|intros t E;BlockAccess.successful E;split;[pc|exact Count]].
Qed.

Local Lemma row k : (k<8)%nat -> frag 9 (inv (S k)) (inv k).
Proof.
 intro K;symbol;do 7 (apply BlockAccess.invariant_cons;[intros ? _;none|keep|]).
 intros s Count;split;[none|intros u Dec].
 assert (Value:reg u RCX=Z.of_nat k /\ zf u=Some(Z.of_nat k=?0)).
 { BlockAccess.successful Dec;unfold set_zf;rewrite Reads.reg_with_pc,Reads.reg_set_flags,Reads.reg_set_reg_same,
     Reads.zf_with_pc,Reads.zf_set_flags.
   change (w64 ((reg s RCX-1) mod 2^32)=Z.of_nat k /\
     Some (((reg s RCX-1) mod 2^32)=?0)=Some (Z.of_nat k=?0)).
   rewrite Count,Z.mod_small by lia;replace (Z.of_nat (S k)-1) with (Z.of_nat k) by lia.
   split;[apply Basics.w64_small;lia|reflexivity]. }
 destruct Value as [Next Zero];split;[none|intros t Branch]. cbn [exec holds] in Branch;rewrite Zero in Branch.
 destruct k as [|k];cbn [Z.of_nat Z.eqb Pos.of_succ_nat] in Branch;injection Branch as <-;split;[pc|exact Next|pc|exact Next].
Qed.

Local Lemma first_digit : frag 3 (inv O) (fun s=>rip s=Bits.w64(o+124)).
Proof. symbol;do 2 (apply BlockAccess.invariant_cons;[intros ? _;none|keep|]).
 intros s C;split;[none|intros t E;BlockAccess.successful E;pc].
Qed.

Theorem initialize : frag ticks (fun s=>rip s=Bits.w64(o+0) /\ reg s RDX=8) (fun s=>rip s=Bits.w64(o+124)).
Proof.
 unfold ticks;eapply BlockAccess.compose;[exact ro|exact setup|].
 eapply BlockAccess.compose;[exact ro|apply BlockAccess.repeat_fragment;[exact ro|apply row]|exact first_digit].
Qed.
End Loop.
