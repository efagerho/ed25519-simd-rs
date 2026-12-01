(* Operand permissions for the first internal call and for the source rows
   of either encoded point. All ranges follow the ELF load bias. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine.core Require Import State.
From Machine.core Require Bits Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Policy Reads.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition base bias:=bias+DecoderBytes.address.
Definition field bias:=bias+HelperBytes.address+0xde0.
Definition indices bias:=base bias+0xb00.
Definition permissions bias ranges:=G.Permissions
 (Permissions.within (base bias) (Z.of_nat(length DecoderBytes.symbol_bytes))) (RegionAccess.in_regions ranges).
Definition entry bias:=permissions bias [(field bias,32)].
Definition encoding bias src:=permissions bias [(src,256);(indices bias,128)].

Lemma fetch bias ranges j : (j<length DecoderBytes.symbol_bytes)%nat ->
 G.executable (permissions bias ranges) (base bias+Z.of_nat j)=true.
Proof. intro J;apply Permissions.within_spec;lia. Qed.

Section Decoder.
Variables (bias:Z) (writes:policy).
Local Notation code:=DecoderBytes.symbol_bytes.
Local Ltac address :=
 unfold indices,field,base,DecoderBytes.address,HelperBytes.address in *;
 cbn [Z.of_nat] in *;lia.
Local Ltac load_span :=
 unfold Permissions.data_allowed;apply Permissions.single_span;unfold Step.ea;
 cbn [Instr.tuple Step.disp_value];try rewrite Z.mul_1_r;
 try rewrite Z.add_0_r.

Lemma prologue : fits64 (field bias) 32 ->
 BlockAccess.operands (entry bias) writes (base bias) code 0 15 (fun _=>True).
Proof.
 intros [Lo Hi];BlockAccess.decode_operands.
 BlockAccess.invariant_operands ltac:(intros s _;first [solve [intros ? ? []]|
   load_span;rewrite Basics.w64_small by address;
   eapply RegionAccess.span_region with (base:=field bias) (size:=32);[now left|exact Lo|exact Hi|address|address]])
   ltac:(intros;exact I).
Qed.

Lemma transpose src : fits64 src 256 -> fits64 (indices bias) 128 ->
 BlockAccess.operands (encoding bias src) writes (base bias) code 244 16
   (fun s=>reg s RSI=src).
Proof.
 intros [Src End] [Idx Last];BlockAccess.decode_operands.
 BlockAccess.invariant_operands ltac:(intros s Ptr;first [solve [intros ? ? []]|
   load_span;first [rewrite Ptr,Basics.w64_small by address;
     eapply RegionAccess.span_region with (base:=src) (size:=256);[now left|exact Src|exact End|address|address]
    |rewrite Basics.w64_small by address;
     eapply RegionAccess.span_region with (base:=indices bias) (size:=128);[now right;left|exact Idx|exact Last|address|address]]])
   ltac:(intros s t Ptr E;BlockAccess.successful E;exact Ptr).
Qed.
End Decoder.
