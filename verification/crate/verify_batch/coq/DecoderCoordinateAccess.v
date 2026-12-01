(* Both encoded points use this finish. The field calls return to their
   actual caller with its point, power and stack pointers intact. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine.core Require Import State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Images Policy Reads RegisterCalls.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Decode Require ProductAccess DecoderBytes HelperBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=DecoderBytes.symbol_bytes.
Local Notation images:=ProductAccess.images.
Definition ranges bias point power sp:=[(power,320);(point+320,320);(point+960,320);(sp-24,32);
 (bias+HelperBytes.address+0xe20,40);(bias+DecoderBytes.address+0xb80,8);(bias+DecoderBytes.address+0xba0,8)].
Definition permissions bias point power sp:=G.Permissions (BlockAccess.image_byte bias images)
 (RegionAccess.in_regions (ranges bias point power sp)).
Definition ticks:=(1+((1+ProductAccess.loaded_ticks)+(5+((1+(6+(ProductAccess.ticks+1)))+
 (33+((1+ProductAccess.loaded_ticks)+14))))))%nat.

Section Finish.
Variables (bias point power sp:Z) (writes:policy).
Local Notation o:=(bias+DecoderBytes.address).
Local Notation p:=(permissions bias point power sp).
Local Notation frag:=(BlockAccess.fragment p writes bias images).
Definition pointers s:=reg s RDI=point /\ reg s RSI=power /\ reg s RSP=sp.
Local Definition at_pc off s:=rip s=Bits.w64(o+off) /\ pointers s.
Local Definition operand off rhs s:=rip s=Bits.w64(o+off) /\ reg s R8=rhs /\ pointers s.
Hypotheses (ro:Images.readonly bias images writes)
 (point_fit:fits64 point 1280) (power_fit:fits64 power 320) (stack:0<=sp-24 /\ sp+8<=2^64)
 (sqrt_fit:fits64 (bias+HelperBytes.address+0xe20) 40)
 (literal_fit:fits64 (o+0xb80) 40).
Local Lemma executable : BlockAccess.executable (G.executable p) bias images.
Proof. apply BlockAccess.mapped_executable. Qed.
Local Ltac block := apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ ro executable (or_introl eq_refl));
 BlockAccess.decode_operands.
Local Ltac pc := rewrite Reads.rip_with_pc;f_equal;cbn [Z.of_nat];ring.
Local Ltac keep := let P:=fresh "Inv" in let E:=fresh "One" in intros ? ? P E;BlockAccess.successful E;exact P.
Local Ltac none := intros ? ? [].
Local Ltac bounds := unfold DecoderBytes.address,HelperBytes.address in *;cbn [Z.of_nat] in *;lia.
Local Ltac region a n := eapply RegionAccess.span_region with (base:=a) (size:=n);
 [cbn [In ranges];tauto|bounds|bounds|bounds|bounds].
Local Lemma argument : frag 1 (at_pc 1076) (operand 1079 power).
Proof.
 block;intros s P;split;[none|intros t E;BlockAccess.successful E;split;[pc|split;[|exact P]]].
 destruct P as [_ [SI _]];rewrite Reads.reg_with_pc,Reads.reg_set_reg_same.
 change (Bits.w64(reg s RSI mod 2^64)=power);rewrite SI;destruct power_fit;unfold Bits.w64;rewrite Z.mod_mod by lia;apply Z.mod_small;lia.
Qed.

Local Lemma product off rhs : Images.fetch images (DecoderBytes.address+off)=Some(5%nat,CALL(0xa57-(off+5))) ->
 fits64 rhs 320 -> In (rhs,320) (ranges bias point power sp) ->
 frag (1+ProductAccess.loaded_ticks) (operand off rhs) (at_pc (off+5)).
Proof.
 intros Call Fit Member s t Map [PC [Arg [DI [SI SP]]]] Raw;destruct stack as [Lo Hi].
 destruct (ProductAccess.invoke_return bias rhs sp p writes executable ro Fit ltac:(lia)
   ltac:(intros;destruct Fit;eapply RegionAccess.span_region;[exact Member|lia|lia|lia|lia])
   ltac:(intros;region (sp-24) 32) _ _ _ _ _ Call ltac:(cbn [Z.of_nat];ring) Map
   ltac:(rewrite Z.add_assoc;exact PC) Arg SP Raw) as (Run & End & Top & Args).
 split;[exact Run|split;[rewrite End;f_equal;cbn [Z.of_nat];ring|]].
 unfold pointers;rewrite Args,Args by discriminate;auto.
Qed.

Local Lemma save_candidate : frag 5 (at_pc 1084) (at_pc 1119).
Proof.
 block;do 4 (apply BlockAccess.invariant_cons;[intros s _;none|keep|]).
 intros s P;split;[none|intros t E;BlockAccess.successful E;split;[pc|exact P]].
Qed.

Local Lemma correction : frag (1+(6+(ProductAccess.ticks+1))) (at_pc 1119) (at_pc 1124).
Proof.
 intros s t Map [PC P] Raw;destruct P as [DI [SI SP]];destruct stack as [Lo Hi].
 destruct (Policy.run_prefix _ _ 1 _ _ Raw) as (a & Call & Tail).
 assert (F:Images.fetch images (DecoderBytes.address+1119)=Some(5%nat,CALL(0xa23-1124))) by (vm_compute;reflexivity).
 destruct (RegisterCalls.direct_call _ _ _ _ _ _ _ _ _ _ executable Map F ltac:(rewrite Z.add_assoc;exact PC)
   SP ltac:(lia) Call) as (Push & Child & Top & Word & Args).
 set (link:=DecoderBytes.address+1124).
 set (frame:=fun v=>reg v RSP=sp-8 /\ load 8 v (sp-8)=Bits.w64(bias+link) /\
   reg v RDI=point /\ reg v RSI=power).
 assert (A:frame a).
 { unfold frame,link;rewrite (Args RDI),(Args RSI) by discriminate;repeat split;auto. }
 assert (Ma:=Images.images_after _ _ _ _ _ _ ro Map Call).
 assert (Lit:BlockAccess.block_contract p writes o code 0xa23 6 frame
   (fun v=>rip v=Bits.w64(bias+(DecoderBytes.address+0xa79)) /\ frame v)).
 { destruct sqrt_fit as [L H];BlockAccess.decode_operands.
   do 5 (apply BlockAccess.invariant_cons;
    [intros v _;unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;cbn [tuple disp_value];
     unfold DecoderBytes.address,HelperBytes.address in *;rewrite Basics.w64_small by lia;region (bias+HelperBytes.address+0xe20) 40
    |keep|]).
   intros v P;split;[none|intros u E;BlockAccess.successful E;split;[pc|exact P]]. }
 destruct (Policy.run_prefix _ _ 6 _ _ Tail) as (b & Loads & Kernel).
 destruct (BlockAccess.image_block _ _ _ _ _ _ _ _ _ _ _ _ ro executable (or_introl eq_refl) Ma Lit
   ltac:(rewrite Child;f_equal;cbn [Z.of_nat];ring) A Loads) as (Prelude & Entry & Stack & Saved & Point & Power).
 destruct (ProductAccess.returning bias sp p writes executable ro ltac:(lia) ltac:(intros;region (sp-24) 32)
   link b t (Images.images_after _ _ _ _ _ _ ro Ma Loads) Entry Stack Saved Kernel) as (Body & End & Rest & Same).
 split;[eapply Permissions.run_append;[exact Push|eapply Permissions.run_append;eassumption]|].
 split;[rewrite End;unfold link;f_equal;ring|unfold pointers;rewrite Same,Same by discriminate;auto].
Qed.

Local Ltac load_literal := unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;cbn [tuple disp_value];
 rewrite Basics.w64_small by lia;first [solve [region (o+0xb80) 8]|solve [region (o+0xba0) 8]].
Local Lemma sign_and_y : frag 33 (at_pc 1124) (operand 1340 (point+320)).
Proof.
 destruct point_fit as [PL PH];destruct literal_fit as [LL LH];block.
 do 32 (apply BlockAccess.invariant_cons;
   [intros s [DI [SI SP]];first [solve [none]|solve [load_literal]|
      apply Permissions.masked_qwords_allowed;[discriminate|intros j J Active;unfold ea;cbn [disp_value];
      rewrite DI,Basics.w64_small by lia;region (point+960) 320]]
   |keep|]).
 intros s P;split;[none|intros t E;BlockAccess.successful E;split;[pc|split;[|exact P]]].
 destruct P as [DI _];rewrite Reads.reg_with_pc,Reads.reg_set_reg_same;unfold ea;cbn [tuple disp_value].
 rewrite DI,Basics.w64_idem,Basics.w64_small by lia;lia.
Qed.

Local Lemma return_point : frag 14 (at_pc 1345) (fun _=>True).
Proof.
 destruct literal_fit as [LL LH];destruct stack as [SL SH];block.
 do 13 (apply BlockAccess.invariant_cons;[intros s _;first [solve [none]|load_literal]|keep|]).
 intros s [_ [_ SP]];split;[unfold Permissions.data_allowed;apply Permissions.single_span;rewrite SP;region (sp-24) 32|intros;exact I].
Qed.

Theorem tail : frag ticks (at_pc 1076) (fun _=>True).
Proof.
 unfold ticks;eapply BlockAccess.compose;[exact ro|exact argument|].
 eapply BlockAccess.compose;[exact ro|apply product;[vm_compute;reflexivity|exact power_fit|now left]|].
 eapply BlockAccess.compose;[exact ro|exact save_candidate|].
 eapply BlockAccess.compose;[exact ro|exact correction|].
 eapply BlockAccess.compose;[exact ro|exact sign_and_y|].
 eapply BlockAccess.compose;[exact ro|apply product;[vm_compute;reflexivity|destruct point_fit;unfold fits64;lia|now right;left]|exact return_point].
Qed.
End Finish.
