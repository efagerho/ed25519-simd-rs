(* Both transfers between field passes are register-only, including the call
   push. The cached-add certificate then supplies the callee's read bound. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun.
From Machine.core Require Import State Instr Step Bits.
From Machine.core.theory Require Permissions BlockAccess Images Reads.
From Machine Require sym.cursors.Related sym.cursors.CursorProgram.
From Ed25519Simd.KeyTable Require Import CallLayout.
From Ed25519Simd.KeyTable Require BuilderBlocks FieldAccess ObjectBytes.
Import ListNotations. Local Open Scope Z_scope.
Section S.
Variables (root:cpu) (bias:Z) (e:layout).
Hypothesis Site:environment root bias e.
Local Notation o:=(base bias).
Local Notation perm:=(BuilderBlocks.field_permissions bias e).
Local Ltac code ro:=apply (BlockAccess.symbol_fragment perm _ bias FieldAccess.images origin text _ _ _ _ ro
 (BlockAccess.mapped_executable _ _) (or_introl eq_refl));BlockAccess.decode_operands.
Local Ltac fixed Site:=intros pol Permit;eapply (CursorProgram.fixed_segment _ _ pol (fun a bs=>a=o /\ bs=text) Permit);
 [intros a bs [-> ->];apply (symbols _ _ _ (site_images Site)),builder_in|split;reflexivity|eassumption].
Local Ltac none:=intros;apply BlockAccess.without_reads;repeat constructor.
Lemma call digit p q ks:1<=digit<8 -> ip p=o+1947 -> regs(machine p) 15%nat=digit ->
 segment o text 7 p=Some q -> BuilderBlocks.checked root bias e p ks q ks.
Proof.
 intros D PC V Run;eapply (BuilderBlocks.certify _ _ _ Site 7) with (pre:=fun s=>rip s=w64(o+1947) /\ reg s R15=digit).
 - fixed Site.
 - intros s [At [W [_ R]]];split;[now rewrite At,PC|rewrite (Related.rd_reg _ _ _ _ W R);exact V].
 - intros pol RO;change 7%nat with (2+5)%nat.
   eapply BlockAccess.compose with (mid:=fun s=>rip s=w64(o+1953) /\ True);[exact RO| |].
   + code RO;intros s Digit;split;[intros ? ? []|intros u Cmp].
     assert (Z:zf u=Some false).
     { cbn [exec alu_result writes_result] in Cmp;rewrite Digit in Cmp;injection Cmp as <-.
       change (Some ((digit mod 2^32 - 8) mod 2^32 =? 0) = Some false).
       rewrite (Z.mod_small digit) by lia;f_equal;apply Z.eqb_neq.
       replace (digit-8) with (digit-8+2^32+(-1)*2^32) by ring;rewrite Z.mod_add by lia;rewrite Z.mod_small by lia;lia. }
     split;[intros ? ? []|intros t Jump];cbn [exec holds] in Jump;rewrite Z in Jump;injection Jump as <-.
     split;[rewrite Reads.rip_with_pc;f_equal;unfold base;ring|exact I].
   + code RO;none.
Qed.
Lemma next p q ks:ip p=o+1974 -> segment o text 4 p=Some q -> BuilderBlocks.checked root bias e p ks q ks.
Proof.
 intros PC Run;eapply (BuilderBlocks.certify _ _ _ Site 4) with (pre:=fun s=>rip s=w64(o+1974) /\ True).
 - fixed Site.
 - intros s [At _];split;[now rewrite At,PC|exact I].
 - intros pol RO;change 4%nat with (2+2)%nat.
   eapply BlockAccess.compose with (mid:=fun s=>rip s=w64(o+110) /\ True);[exact RO| |].
   + code RO;intros s _;split;[intros ? ? []|intros u Inc];split;[intros ? ? []|intros t Jump].
     BlockAccess.successful Jump;split;[rewrite Reads.rip_with_pc;f_equal;unfold base;ring|exact I].
   + code RO;none.
Qed.
End S.
