(* After Y is squared, setup computes and stores u, v, and their product.
   Every fetch comes from the decoder or the shared field helper. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine.core Require Import State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Policy Reads RegisterCalls.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Decode Require ProductAccess DecoderKernel DecoderBytes HelperBytes.
From Ed25519Simd.VerifyBatch Require DecoderInputAccess DecoderSquareAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=DecoderBytes.symbol_bytes.
Definition ranges bias point sp:=[(bias+HelperBytes.address+0xe18,8);(bias+DecoderBytes.address+0xb80,8);
 (point,320);(point+640,320);(sp-24,32)].
Definition permissions bias point sp:=G.Permissions (BlockAccess.image_byte bias ProductAccess.images)
 (RegionAccess.in_regions (ranges bias point sp)).
Definition carry_ticks:=(1+(length(DecoderKernel.body DecoderKernel.Carry)+1))%nat.
Definition ticks:=(43+(carry_ticks+(11+((1+ProductAccess.loaded_ticks)+6))))%nat.

Lemma carry_route : RegisterCalls.route carry_ticks 1 ProductAccess.images (DecoderBytes.address+779) []=
 Some (DecoderBytes.address+784,[]).
Proof. vm_compute;reflexivity. Qed.
Lemma multiply_call : Images.fetch ProductAccess.images (DecoderBytes.address+860)=Some(5%nat,CALL(0xa57-865)).
Proof. vm_compute;reflexivity. Qed.

Definition glue bias:=G.Permissions (Permissions.within (bias+DecoderBytes.address) (Z.of_nat(length code))) (fun _=>false).
Definition pair_phases bias key_source r_source key_point r_point sp:=[
 DecoderInputAccess.entry bias;
 DecoderInputAccess.encoding bias key_source;DecoderSquareAccess.permissions bias key_point sp;permissions bias key_point sp;
 glue bias;
 DecoderInputAccess.encoding bias r_source;DecoderSquareAccess.permissions bias r_point sp;permissions bias r_point sp].
Definition pair_ticks:=(15+(16+(DecoderSquareAccess.ticks+(ticks+
 (6+(16+(DecoderSquareAccess.ticks+ticks)))))))%nat.

Lemma select_second bias writes : BlockAccess.block_contract (glue bias) writes (bias+DecoderBytes.address) code 73 3
 (fun s=>reg s R12=2) (fun t=>rip t=Bits.w64(bias+DecoderBytes.address+82)).
Proof.
 BlockAccess.decode_operands;intros s Count;split;[intros ? ? []|intros u Mov].
 assert (N:reg u R12=2) by (BlockAccess.successful Mov;exact Count).
 split;[intros ? ? []|intros v Cmp].
 assert (Z:zf v=Some true).
 { cbn [exec alu_result writes_result] in Cmp;rewrite N in Cmp;injection Cmp as <-;reflexivity. }
 split;[intros ? ? []|intros t Branch];cbn [exec holds] in Branch;rewrite Z in Branch;injection Branch as <-.
 cbn [BlockAccess.checks];rewrite Reads.rip_with_pc;f_equal;ring.
Qed.

Section Setup.
Variables (bias point sp:Z) (writes:policy).
Local Notation o:=(bias+DecoderBytes.address).
Local Notation p:=(permissions bias point sp).
Hypotheses (data:fits64 point 1280) (stack:0<=sp-24 /\ sp+8<=2^64)
 (helper_fit:fits64 (bias+HelperBytes.address) (Z.of_nat(length HelperBytes.symbol_bytes)))
 (decoder_fit:fits64 o (Z.of_nat(length code))).
Local Ltac member := cbn [ranges In];tauto.
Lemma return_slot a : sp-24<=a -> a+8<=sp+8 -> G.span_ok (G.readable p) a 8=true.
Proof. clear data helper_fit decoder_fit;intros;destruct stack;eapply RegionAccess.span_region with (base:=sp-24) (size:=32);[member|lia|lia|lia|lia]. Qed.
Lemma rhs a : point+640<=a -> a+64<=point+960 -> G.span_ok (G.readable p) a 64=true.
Proof. clear stack helper_fit decoder_fit;intros;destruct data;eapply RegionAccess.span_region with (base:=point+640) (size:=320);[member|lia|lia|lia|lia]. Qed.

Lemma scale : BlockAccess.operands p writes o code 509 43 (fun _=>True).
Proof.
 clear data stack;destruct helper_fit as [HL HH];destruct decoder_fit as [DL DH].
 assert (0xe18+8<=Z.of_nat(length HelperBytes.symbol_bytes)) by (vm_compute;discriminate).
 assert (0xb80+8<=Z.of_nat(length code)) by (vm_compute;discriminate).
 BlockAccess.decode_operands.
 Local Ltac address := unfold HelperBytes.address,DecoderBytes.address in *;cbn [Z.of_nat] in *;lia.
 Local Ltac literal a := eapply RegionAccess.span_region with (base:=a) (size:=8);[member|address|address|address|address].
 BlockAccess.invariant_operands ltac:(intros s _;first [solve [intros ? ? []]|
   unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;cbn [tuple disp_value];
   rewrite Basics.w64_small by address;first [solve [literal (bias+HelperBytes.address+0xe18)]|literal (o+0xb80)]])
   ltac:(intros;exact I).
Qed.

Lemma factors : BlockAccess.operands p writes o code 784 11 (fun s=>reg s RDI=point).
Proof.
 clear stack helper_fit decoder_fit;destruct data as [Lo Hi];BlockAccess.decode_operands.
 BlockAccess.invariant_operands ltac:(intros s Ptr;first [solve [intros ? ? []]|
   unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;cbn [tuple disp_value];
   rewrite Ptr,Basics.w64_small by lia;eapply RegionAccess.span_region with (base:=point) (size:=320);
   [member|lia|lia|lia|lia]])
   ltac:(intros s t Ptr E;BlockAccess.successful E;exact Ptr).
Qed.

Lemma finish : BlockAccess.operands p writes o code 865 6 (fun s=>reg s RSP=sp).
Proof.
 BlockAccess.decode_operands.
 do 5 (apply BlockAccess.invariant_cons;[intros ? _ ? ? []|
   intros s t SP E;BlockAccess.successful E;exact SP|]).
 intros s SP;split;[unfold Permissions.data_allowed;apply Permissions.single_span;rewrite SP;apply return_slot;lia|intros;exact I].
Qed.
End Setup.
