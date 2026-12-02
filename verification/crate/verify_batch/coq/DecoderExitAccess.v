(* Between finishes the two-chunk decoder only changes registers and pushes
   a link. Its epilogue reads the five saved registers and the caller's RIP. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Images Reads.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Decode Require DecoderBytes ProductAccess.
From Ed25519Simd.VerifyBatch Require DecoderSetupAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=DecoderBytes.symbol_bytes.
Definition permissions bias top:=G.Permissions (BlockAccess.image_byte bias ProductAccess.images)
 (Permissions.within (top-40) 48).

Section Exit.
Variables (bias top:Z) (writes:policy).
Local Notation o:=(bias+DecoderBytes.address).
Local Notation p:=(permissions bias top).
Lemma switch : Images.readonly bias ProductAccess.images writes ->
 BlockAccess.fragment (DecoderSetupAccess.glue bias) writes bias [(DecoderBytes.address,code)] 7
 (fun s=>rip s=Bits.w64(o+190) /\ reg s R12=2) (fun _=>True).
Proof.
 intros RO;assert (ro:Images.readonly bias [(DecoderBytes.address,code)] writes).
 { intros a bs [E|[]];apply RO;now left. }
 assert (X:BlockAccess.executable (G.executable (DecoderSetupAccess.glue bias)) bias [(DecoderBytes.address,code)]).
 { intros a bs [Eq|[]] j J;injection Eq as <- <-;apply Permissions.within_spec;lia. }
 change 7%nat with (2+5)%nat.
 eapply BlockAccess.compose with (mid:=fun s=>rip s=Bits.w64(o+196) /\ True);[exact ro| |].
 - apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ ro X (or_introl eq_refl));BlockAccess.decode_operands.
   intros s Count;split;[intros ? ? []|intros u Cmp].
   assert (Z:zf u=Some true).
   { cbn [exec alu_result writes_result] in Cmp;rewrite Count in Cmp;injection Cmp as <-;reflexivity. }
   split;[intros ? ? []|intros t Branch];cbn [exec holds] in Branch;rewrite Z in Branch;injection Branch as <-.
   split;[rewrite Reads.rip_with_pc;f_equal;ring|exact I].
 - apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ ro X (or_introl eq_refl));BlockAccess.decode_operands.
   intros;apply BlockAccess.without_reads;repeat constructor.
Qed.

Lemma restore : 0<=top-40 /\ top+8<=2^64 ->
 BlockAccess.operands p writes o code 222 10 (fun s=>reg s RBP=top-8).
Proof.
 intros [Lo Hi];BlockAccess.decode_operands.
 do 2 (apply BlockAccess.invariant_cons;[intros ? _ ? ? []|intros s t BP E;BlockAccess.successful E;exact BP|]).
 intros s BP;split;[intros ? ? []|intros u Lea].
 assert (SP:reg u RSP=top-40).
 { BlockAccess.successful Lea;rewrite Reads.reg_with_pc,Reads.reg_set_reg_same;unfold ea;cbn [disp_value].
   rewrite BP,Basics.w64_idem,Basics.w64_small by lia;lia. }
 assert (slot:forall a,top-40<=a -> a+8<=top+8 -> G.span_ok (G.readable p) a 8=true).
 { intros;apply Permissions.span_checked;split;[lia|split;[change (a+8<=2^64);lia|]].
   intros j J;apply Permissions.within_spec;lia. }
 do 5 (eapply BlockAccess.pop_reads;[discriminate|eassumption|lia|apply slot;lia|intros ? ?]).
 split;[intros ? ? []|intros v Zero];BlockAccess.successful Zero.
 split;[unfold Permissions.data_allowed;apply Permissions.single_span;rewrite Reads.reg_with_pc;match goal with |- context[State.gprs ?src]=>change (G.span_ok (G.readable p) (reg src RSP) 8=true) end;apply slot;lia|intros;exact I].
Qed.
End Exit.
