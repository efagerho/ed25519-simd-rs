(* The eighth pass branches directly to the builder epilogue. The six POPs
   and the caller's RET are the only data reads on this path. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Images Reads.
From Ed25519Simd.KeyTable Require ObjectBytes.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=ObjectBytes.symbol_bytes.
Definition permissions bias top:=G.Permissions (Permissions.within (bias+ObjectBytes.address) (Z.of_nat(length code)))
  (Permissions.within (top-48) 56).
Theorem checked bias top writes :
 let o:=bias+ObjectBytes.address in let images:=[(ObjectBytes.address,code)] in
 Images.readonly bias images writes -> 48<=top -> top+8<=2^64 ->
 BlockAccess.fragment (permissions bias top) writes bias images 11
 (fun s=>rip s=Bits.w64(o+1947) /\ reg s R15=8 /\ reg s RBP=top-8) (fun _=>True).
Proof.
 intros o imgs ro Lo Hi.
 assert (X:BlockAccess.executable (G.executable (permissions bias top)) bias imgs).
 { intros a bs [E|[]] j J;injection E as <- <-;apply Permissions.within_spec;lia. }
 change 11%nat with (2+9)%nat.
 eapply BlockAccess.compose with (mid:=fun s=>rip s=Bits.w64(o+1982) /\ reg s RBP=top-8);[exact ro| |].
 - apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ ro X (or_introl eq_refl));BlockAccess.decode_operands.
   intros s [Digit BP];split;[intros ? ? []|intros u Compare].
   cbn [exec alu_result writes_result] in Compare;rewrite Digit in Compare;injection Compare as <-.
   split;[intros ? ? []|intros t Branch];cbn [exec holds zf with_pc set_flags] in Branch;injection Branch as <-.
   split;[rewrite Reads.rip_with_pc;f_equal;unfold o;ring|exact BP].
 - apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ ro X (or_introl eq_refl));BlockAccess.decode_operands.
   intros s BP;split;[intros ? ? []|intros u Lea].
   assert (SP:reg u RSP=top-48).
   { BlockAccess.successful Lea;rewrite Reads.reg_with_pc,Reads.reg_set_reg_same;unfold ea;cbn [disp_value].
     rewrite BP,Basics.w64_idem,Basics.w64_small by lia;lia. }
   assert (slot:forall a,top-48<=a -> a+8<=top+8 -> G.span_ok (G.readable (permissions bias top)) a 8=true).
   { intros;apply Permissions.span_checked;split;[lia|split;[change (a+8<=2^64);lia|]].
     intros j J;apply Permissions.within_spec;lia. }
   do 6 (eapply BlockAccess.pop_reads;[discriminate|eassumption|lia|apply slot;lia|intros ? ?]).
   split;[intros ? ? []|intros t Z];BlockAccess.successful Z.
   split;[unfold Permissions.data_allowed;apply Permissions.single_span;rewrite Reads.reg_with_pc;
     match goal with |- context[State.gprs ?c]=>change (G.span_ok (G.readable (permissions bias top)) (reg c RSP) 8=true) end;apply slot;lia|intros;exact I].
Qed.
