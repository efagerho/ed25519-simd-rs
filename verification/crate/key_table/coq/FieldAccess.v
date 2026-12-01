(* Read permissions for the four field columns of every signed table pass.
   The product and carry calls use only vector registers and saved RIPs. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State Instr Step Bits.
From Machine.core.theory Require Import Basics Images.
From Machine.core.theory Require Permissions BlockAccess RegisterCalls Reads.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes DecoderKernel ProductAccess.
From Ed25519Simd.KeyTable Require ObjectBytes Fields TableKernels TableLinear.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Definition images:=[(ObjectBytes.address,ObjectBytes.symbol_bytes);(DecoderBytes.address,DecoderBytes.symbol_bytes);
 (HelperBytes.address,HelperBytes.symbol_bytes)].
Definition ranges bias pt top:=[(pt,1280);(top-24,24);(bias+HelperBytes.address+0xde0,32);
 (bias+ObjectBytes.address+2048,232)].
Definition permissions bias pt top:=G.Permissions (BlockAccess.image_byte bias images) (RegionAccess.in_regions (ranges bias pt top)).
Definition start op:=match op with Fields.TwoDT=>124|Fields.YMinusX=>259|Fields.YPlusX=>403|Fields.TwoZ=>517 end.
Definition setup op:=match op with Fields.TwoDT=>14%nat|Fields.YMinusX=>20%nat|_=>15%nat end.
Definition call_ticks op:=(1+((match op with Fields.TwoDT=>ProductAccess.ticks|_=>length(DecoderKernel.body DecoderKernel.Carry) end)+1))%nat.
Definition ticks op:=(setup op+call_ticks op)%nat.
Local Definition route op:=RegisterCalls.route (call_ticks op) 3 images (ObjectBytes.address+TableKernels.site op) [].
Lemma call_route op : route op=Some(ObjectBytes.address+TableKernels.site op+5,[]).
Proof. destruct op;vm_compute;reflexivity. Qed.

Section Pass.
Variables (bias pt top:Z) (pol:policy).
Local Notation o:=(bias+ObjectBytes.address).
Local Notation p:=(permissions bias pt top).
Local Notation raw:=ObjectBytes.symbol_bytes.
Local Notation frag:=(BlockAccess.fragment p pol bias images).
Hypotheses (RO:Images.readonly bias images pol) (P:0<=pt /\ pt+1280<=2^64)
 (Stack:0<=top-24 /\ top<2^64)
 (B:0<=o /\ o+2280<=2^64)
 (H:0<=bias+HelperBytes.address+0xde0 /\ bias+HelperBytes.address+0xe00<=2^64).
Definition at_ off s:=rip s=w64(o+off) /\ reg s R12=pt /\ reg s RSP=top.
Local Lemma any_range a k base len : In (base,len) (ranges bias pt top) ->
 0<=base -> base+len<=2^64 -> base<=a -> a+Z.of_nat k<=base+len -> G.span_ok (G.readable p) a k=true.
Proof. apply RegionAccess.span_region. Qed.
Local Ltac bounds:=cbv [ObjectBytes.address HelperBytes.address start TableKernels.site Z.of_nat] in *;lia.
Local Lemma arguments op : frag (setup op) (at_ (start op)) (at_ (TableKernels.site op)).
Proof.
 destruct op;unfold at_;apply (BlockAccess.symbol_fragment p pol bias images ObjectBytes.address raw _ _ _ _ RO (BlockAccess.mapped_executable _ _) (or_introl eq_refl));
 BlockAccess.decode_operands.
 Local Ltac span :=
   first [solve [intros ? ? []]| unfold Permissions.data_allowed;apply Permissions.single_span;
     unfold ea;cbn [tuple disp_value];
     match goal with | A:reg ?s R12=pt |- _=>rewrite ?A end;
     rewrite w64_small by bounds;
     first [solve [eapply any_range with (base:=pt)(len:=1280);[now left|bounds|bounds|bounds|bounds]]
           |solve [eapply any_range with (base:=bias+HelperBytes.address+0xde0)(len:=32);
                    [do 2 right;now left|bounds|bounds|bounds|bounds]]
           |solve [eapply any_range with (base:=o+2048)(len:=232);
                    [do 3 right;now left|bounds|bounds|bounds|bounds]]]].
 Local Ltac next:=apply BlockAccess.invariant_cons;[intros ? [Pt Sp];span|
   intros s t [Pt Sp] E;BlockAccess.successful E;exact (conj Pt Sp)|].
 1:do 13 next. 2:do 19 next. 3,4:do 14 next.
 all: intros s [Pt Sp];split;[span|intros t E;BlockAccess.successful E;split;[rewrite Reads.rip_with_pc;f_equal;unfold start,TableKernels.site;cbn [Z.of_nat];ring|exact (conj Pt Sp)]].
Qed.
Lemma field op:frag (ticks op) (at_ (start op)) (at_ (TableKernels.site op+5)).
Proof.
 unfold ticks;eapply BlockAccess.compose;[exact RO|apply arguments|].
 intros s t Im [PC [Pt Sp]] Run.
 destruct (RegisterCalls.checked_route p pol bias images top 3 RO (BlockAccess.mapped_executable _ _) Stack
   ltac:(intros a L U;eapply any_range with (base:=top-24)(len:=24);[right;now left|bounds|bounds|bounds|bounds])
   _ _ _ _ _ _ _ (call_route op) Im ltac:(rewrite <-Z.add_assoc in PC;exact PC) ltac:(cbn;lia)
   ltac:(unfold RegisterCalls.pointer;cbn;lia) I Run) as (Checked & Next & Top & _ & Args).
 split;[exact Checked|split;[rewrite Next;f_equal;ring|split;[rewrite Args by discriminate;exact Pt|]]].
 unfold RegisterCalls.pointer in Top;cbn in Top;lia.
Qed.
End Pass.
