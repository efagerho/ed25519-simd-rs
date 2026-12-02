(* From the transposed words through the square of Y. The caller saves the
   unpacked limbs and passes their address to the multiplication helper. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine.core Require Import State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Images Policy Reads.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Decode Require ProductAccess DecoderBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=DecoderBytes.symbol_bytes.
Local Notation images:=ProductAccess.images.
Definition permissions bias point sp:=G.Permissions (BlockAccess.image_byte bias images)
 (RegionAccess.in_regions [(point+320,320);(sp-24,24)]).
Definition ticks:=(23+(1+ProductAccess.loaded_ticks))%nat.

Section Square.
Variables (bias point sp:Z) (writes:policy).
Hypotheses (buffer:fits64 point 1280) (stack:0<=sp-24 /\ sp<2^64).
Local Notation o:=(bias+DecoderBytes.address).
Local Notation perm:=(permissions bias point sp).

Local Lemma arguments : BlockAccess.block_contract perm writes o code 355 23
 (fun s=>reg s RDI=point /\ reg s RSP=sp)
 (fun t=>reg t R8=point+320 /\ reg t RSP=sp /\ rip t=Bits.w64(bias+(DecoderBytes.address+504))).
Proof.
 destruct buffer as [L H];destruct stack as [SL SH];BlockAccess.decode_operands.
 do 22 (apply BlockAccess.invariant_cons;[intros ? _ ? ? []|
   intros s t P E;BlockAccess.successful E;exact P|]).
 intros s [DI SP];split;[intros ? ? []|intros u Lea].
 BlockAccess.successful Lea;split.
 - rewrite Reads.reg_with_pc,Reads.reg_set_reg_same.
   unfold ea;cbn [tuple disp_value];rewrite DI,Basics.w64_idem,Basics.w64_small by lia;ring.
 - split;[exact SP|rewrite Reads.rip_with_pc;f_equal;cbn [Z.of_nat];ring].
Qed.

Theorem square s t : Images.readonly bias images writes -> Images.images_ok bias images s ->
 rip s=Bits.w64(o+355) -> reg s RDI=point -> reg s RSP=sp ->
 Step.run writes ticks s=Some t -> G.run perm writes ticks s=Some t.
Proof.
 intros RO Im PC DI SP Exec.
 assert (Sym:In (DecoderBytes.address,code) images) by now left.
 pose proof (BlockAccess.mapped_executable bias images) as X.
 destruct (Policy.run_prefix _ _ _ _ _ Exec) as (a & Enter & Tail).
 destruct (BlockAccess.image_block perm writes bias images _ _ _ _ _ _ _ _ RO X Sym Im arguments PC (conj DI SP) Enter)
   as [First [Arg [Top At]]].
 assert (Ma:=Images.images_after _ _ _ _ _ _ RO Im Enter).
 eapply Permissions.run_append;[exact First|].
 eapply ProductAccess.invoke with (rhs:=point+320) (top:=sp) (off:=DecoderBytes.address+504) (width:=5%nat) (rel:=0xa57-509);[exact X|exact RO| |exact stack| | |vm_compute;reflexivity|ring|exact Ma|exact At|exact Arg|exact Top|exact Tail].
 - destruct buffer;unfold fits64;lia.
 - destruct buffer;intros;eapply RegionAccess.span_region with (base:=point+320) (size:=320);[now left|lia|lia|lia|lia].
 - destruct stack;intros;eapply RegionAccess.span_region with (base:=sp-24) (size:=24);[right;now left|lia|lia|lia|lia].
Qed.
End Square.
