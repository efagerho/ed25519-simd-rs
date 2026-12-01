(* The decoder reloads the field constants following the pow2 RET. For
   either finish it squares the selected power and multiplies by saved uv. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine.core Require Import State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Images Policy Reads RegisterCalls.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Decode Require DecoderKernel ProductAccess DecoderBytes HelperBytes.
From Ed25519Simd.VerifyBatch Require DecoderInputAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=DecoderBytes.symbol_bytes.
Local Notation images:=ProductAccess.images.
Definition ranges power uv sp:=[(power,320);(uv,320);(sp-24,24)].
Definition permissions bias power uv sp:=G.Permissions (BlockAccess.image_byte bias images)
 (RegionAccess.in_regions (ranges power uv sp)).
Definition square_ticks:=(1+(length (DecoderKernel.body DecoderKernel.Square)+1))%nat.
Definition test_ticks:=((5+square_ticks)+(1+(1+ProductAccess.loaded_ticks)))%nat.

Lemma square_route : RegisterCalls.route square_ticks 1 images (DecoderBytes.address+935) []=
 Some (DecoderBytes.address+940,[]).
Proof. vm_compute;reflexivity. Qed.
Lemma product_call : Images.fetch images (DecoderBytes.address+947)=Some(5%nat,CALL(0xa57-952)).
Proof. vm_compute;reflexivity. Qed.

Section Return.
Variables (bias:Z) (writes:policy).
Local Notation o:=(bias+DecoderBytes.address).
Local Notation literals:=(DecoderInputAccess.entry bias).
Lemma constants : fits64 (DecoderInputAccess.field bias) 32 ->
 BlockAccess.block_contract literals writes o code 126 5 (fun _=>True)
 (fun s=>rip s=Bits.w64(o+176)).
Proof.
 intros [L H];BlockAccess.decode_operands.
 Local Ltac literal := unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;
   cbn [tuple disp_value];unfold DecoderInputAccess.field,DecoderBytes.address,HelperBytes.address in *;
   rewrite Basics.w64_small by lia;eapply RegionAccess.span_region with (base:=bias+HelperBytes.address+0xde0) (size:=32);
   [now left|..];unfold HelperBytes.address;lia.
 do 4 (apply BlockAccess.invariant_cons;[intros s _;literal|intros;exact I|]).
 intros s _;split;[intros ? ? []|intros t E;BlockAccess.successful E].
 cbn [BlockAccess.checks];rewrite Reads.rip_with_pc;f_equal;ring.
Qed.

Lemma to_finish s t : Images.images_ok bias images s -> Images.readonly bias images writes ->
 fits64 (DecoderInputAccess.field bias) 32 -> rip s=Bits.w64(o+126) ->
 Step.run writes 9 s=Some t -> G.run literals writes 9 s=Some t.
Proof.
 intros Map RO Fit PC Raw;assert (D:In (DecoderBytes.address,code) images) by now left.
 destruct (Policy.run_prefix writes 4 5 s t Raw) as (u & A & B).
 assert (block:forall off n pre post v z,Images.images_ok bias images v ->
   BlockAccess.block_contract literals writes o code off n pre post ->
   rip v=Bits.w64(o+off) -> pre v -> Step.run writes n v=Some z ->
   G.run literals writes n v=Some z /\ post z).
 { intros off n pre post v z Im;apply BlockAccess.run_symbol_post;
   [exact (proj1(Im _ _ D))|exact (proj2(Im _ _ D))|exact (RO _ _ D)|apply DecoderInputAccess.fetch]. }
 destruct (block _ _ _ _ s u Map (constants Fit) PC I A) as [First IP].
 assert (Last:BlockAccess.operands literals writes o code 176 4 (fun _=>True)).
 { BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor. }
 eapply (Permissions.run_append _ _ 5 4);[exact First|].
 exact (proj1 (block _ _ _ _ u t (Images.images_after _ _ _ _ _ _ RO Map A) Last IP I B)).
Qed.
End Return.

Section Roots.
Variables (bias power uv sp:Z) (writes:policy).
Local Notation o:=(bias+DecoderBytes.address).
Local Notation p:=(permissions bias power uv sp).
Local Ltac member:=cbn [ranges In];tauto.
Hypotheses (powers:fits64 power 320) (product:fits64 uv 320) (stack:0<=sp-24 /\ sp<2^64).
Lemma slot a : sp-24<=a -> a+8<=sp -> G.span_ok (G.readable p) a 8=true.
Proof. intros;destruct stack;eapply RegionAccess.span_region with (base:=sp-24) (size:=24);[member|lia|lia|lia|lia]. Qed.
Lemma uv_row a : uv<=a -> a+64<=uv+320 -> G.span_ok (G.readable p) a 64=true.
Proof. intros;destruct product;eapply RegionAccess.span_region with (base:=uv) (size:=320);[member|lia|lia|lia|lia]. Qed.

Local Lemma power_loads : BlockAccess.block_contract p writes o code 901 5
 (fun s=>reg s RSI=power /\ reg s RSP=sp) (fun t=>rip t=Bits.w64(bias+(DecoderBytes.address+935)) /\ reg t RSP=sp).
Proof.
 destruct powers as [L H];BlockAccess.decode_operands.
 Local Ltac row Ptr := unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;cbn [tuple disp_value];
  rewrite Ptr,Basics.w64_small by lia;eapply RegionAccess.span_region with (base:=power) (size:=320);[member|lia|lia|lia|lia].
 do 4 (apply BlockAccess.invariant_cons;[intros s [Ptr _];row Ptr|intros s t P E;BlockAccess.successful E;exact P|]).
 intros s [Ptr SP];split;[row Ptr|intros t E;BlockAccess.successful E;split;
   [rewrite Reads.rip_with_pc;f_equal;cbn [Z.of_nat];ring|exact SP]].
Qed.

Lemma square s t : Images.images_ok bias images s -> Images.readonly bias images writes ->
 rip s=Bits.w64(o+901) -> reg s RSI=power -> reg s RSP=sp -> Step.run writes (5+square_ticks) s=Some t ->
 G.run p writes (5+square_ticks) s=Some t.
Proof.
 intros Map RO PC SI SP Raw;destruct (Policy.run_prefix _ _ _ _ _ Raw) as (u & Load & Body).
 assert (X:BlockAccess.executable (G.executable p) bias images) by apply BlockAccess.mapped_executable.
 destruct (BlockAccess.image_block _ _ _ _ _ _ _ _ _ _ _ _ RO X (or_introl eq_refl) Map power_loads PC (conj SI SP) Load)
   as [First [IP Top]].
 eapply Permissions.run_append;[exact First|].
 exact (proj1 (RegisterCalls.balanced p writes bias images sp 1 RO X ltac:(destruct stack;cbn [Z.of_nat];lia)
   ltac:(intros;apply slot;cbn [Z.of_nat] in *;lia) _ _ _ u t square_route
   (Images.images_after _ _ _ _ _ _ RO Map Load) IP Top Body)).
Qed.

Lemma multiply s t : Images.images_ok bias images s -> Images.readonly bias images writes ->
 rip s=Bits.w64(o+940) -> reg s RDI+960=uv -> reg s RSP=sp -> Step.run writes (1+(1+ProductAccess.loaded_ticks)) s=Some t ->
 G.run p writes (1+(1+ProductAccess.loaded_ticks)) s=Some t.
Proof.
 intros Map RO PC Ptr SP Raw;destruct (Policy.run_prefix writes (1+ProductAccess.loaded_ticks) 1 _ _ Raw) as (u & Lea & Body).
 assert (X:BlockAccess.executable (G.executable p) bias images) by apply BlockAccess.mapped_executable.
 assert (Arg:BlockAccess.block_contract p writes o code 940 1
   (fun v=>reg v RDI+960=uv /\ reg v RSP=sp)
   (fun v=>rip v=Bits.w64(bias+(DecoderBytes.address+947)) /\ reg v R8=uv /\ reg v RSP=sp)).
 { destruct product as [L H];BlockAccess.decode_operands;intros v [DI Top];split;[intros ? ? []|].
   intros z E;BlockAccess.successful E;split;[rewrite Reads.rip_with_pc;f_equal;ring|split;[|exact Top]].
   rewrite Reads.reg_with_pc,Reads.reg_set_reg_same;unfold ea;cbn [tuple disp_value];
   rewrite Basics.w64_idem,Basics.w64_small by lia;lia. }
 destruct (BlockAccess.image_block _ _ _ _ _ _ _ _ _ _ _ _ RO X (or_introl eq_refl) Map Arg PC (conj Ptr SP) Lea)
   as [First [IP [R8 Top]]].
 eapply Permissions.run_append;[exact First|];eapply (ProductAccess.invoke bias uv sp p writes X RO product stack);
 [apply uv_row|apply slot|exact product_call|ring|exact (Images.images_after _ _ _ _ _ _ RO Map Lea)|exact IP|exact R8|exact Top|exact Body].
Qed.
End Roots.

(* The two low-digit comparisons and the u=0 alternative share this
   straight-line block. Mask values never change its source addresses. *)
Definition comparisons bias point:=DecoderInputAccess.permissions bias
 [(point,320);(bias+DecoderBytes.address+0xb88,24)].
Lemma compare_operands bias point writes : fits64 point 320 ->
 fits64 (bias+DecoderBytes.address) (Z.of_nat(length code)) ->
 BlockAccess.operands (comparisons bias point) writes (bias+DecoderBytes.address) code 952 19 (fun s=>reg s RDI=point).
Proof.
 intros [DL DH] [CL CH].
 assert (0xb88+24<=Z.of_nat(length code)) by (vm_compute;discriminate).
 BlockAccess.decode_operands.
 Local Ltac range a n:=eapply RegionAccess.span_region with (base:=a) (size:=n);[cbn [In];tauto|lia|lia|lia|lia].
 BlockAccess.invariant_operands ltac:(intros s DI;first [solve [intros ? ? []]|
   unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;cbn [tuple disp_value];
   first [rewrite DI,Basics.w64_small by lia;range point 320|
     rewrite Basics.w64_small by lia;range (bias+DecoderBytes.address+0xb88) 24]])
   ltac:(intros s t DI E;BlockAccess.successful E;exact DI).
Qed.
