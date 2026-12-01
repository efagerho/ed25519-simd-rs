(* Three RIP-relative permutation vectors are the only data reads between
   the end of field arithmetic and the comparison for the next digit. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.MemoryGeometry.
From Machine.core Require State Bits.
From Machine.core.theory Require Permissions BlockAccess Images.
From Machine Require sym.cursors.CursorProgram sym.regions.RegionAccess.
From Ed25519Simd.routes Require PackedStores.
From Ed25519Simd.KeyTable Require Import CallLayout.
From Ed25519Simd.KeyTable Require BuilderBlocks FieldAccess TablePackRows TablePackLiterals TableTranspose.
Import ListNotations. Local Open Scope Z_scope.
Module C:=CursorProgram.
Section Pass.
Variables (root:cpu) (bias:Z) (e:layout).
Hypothesis Site:environment root bias e.
Local Notation perm:=(BuilderBlocks.field_permissions bias e).
Local Notation allowed:=(writable e).
Local Notation o:=(base bias).
Local Definition here a bs:=a=o /\ bs=text.
Local Lemma placed a bs:here a bs -> fits64 a (Z.of_nat(length bs)) /\ available root allowed a bs.
Proof. intros [-> ->];apply (symbols _ _ _ (site_images Site)),builder_in. Qed.
Lemma transpose p ks q:ip p=o+756 -> TableTranspose.execute bias p=Some q -> BuilderBlocks.checked root bias e p ks q ks.
Proof. apply (BuilderBlocks.no_reads _ _ _ Site 756 (length TableTranspose.code+1));intro pol;BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor. Qed.

Lemma literals p ks q out:ip p=o+1168 -> TablePackLiterals.execute bias p ks=Some(q,out) ->
 BuilderBlocks.checked root bias e p ks q out.
Proof.
 intros PC Go;eapply (BuilderBlocks.certify _ _ _ Site 5) with (pre:=fun s=>State.rip s=Bits.w64(o+1168) /\ True).
 - intros pol Allow;unfold TablePackLiterals.execute in Go;eapply (C.scalar_then root allowed pol 4 1 (segment o text 4) (MaskedResult.execute o TablePackLiterals.move));[apply (C.segment_procedure _ _ _ here Allow placed);split;reflexivity|
     intros a k b k' M;exact (C.masked_count _ _ pol _ _ _ _ _ _ M)|exact Go].
 - intros s [Ip _];split;[now rewrite Ip,PC|exact I].
 - intros pol RO;apply (BlockAccess.symbol_fragment perm pol bias FieldAccess.images origin text 1168 5 _ _ RO (BlockAccess.mapped_executable _ _) (or_introl eq_refl)).
   destruct (proj1(symbols _ _ _ (site_images Site) _ _ builder_in)) as [L H].
   change (bias+origin+2280<=2^64) in H;BlockAccess.decode_operands.
   Local Ltac bound:=cbv [base origin ObjectBytes.address Z.of_nat] in *;lia.
   do 3 (apply BlockAccess.invariant_cons;[intros s _;unfold Permissions.data_allowed;apply Permissions.single_span;
     unfold Step.ea;rewrite Basics.w64_small by bound;
     apply RegionAccess.span_region with (base:=o+2048)(size:=232);[do 3 right;now left|bound|bound|bound|bound]|
     intros;exact I|]).
   intros;apply BlockAccess.without_reads;repeat constructor.
Qed.

Local Lemma pack_count pol (allow:forall x,allowed x -> State.writable pol x=true) ops:
 C.counted_masks root allowed pol (length ops) (PackedStores.execute o text ops).
Proof.
 induction ops as [|v ops IH].
 - intros p ks q out [= <- <-];constructor;[exists [];now rewrite app_nil_r|intros s A _;exists s;auto].
 - change (length(v::ops)) with (1+length ops)%nat.
   apply C.masks_then;[|exact IH];destruct v;try (apply C.counted_keep,(C.segment_procedure _ _ _ here allow placed);split;reflexivity).
   intros a k b k' Go;exact (C.masked_count _ _ pol _ _ _ _ _ _ Go).
Qed.
Lemma rows first p ks q out:ip p=o+Z.of_nat(TablePackRows.start first) -> TablePackRows.run bias first p ks=Some(q,out) ->
 BuilderBlocks.checked root bias e p ks q out.
Proof.
 intros PC Go;eapply (BuilderBlocks.certify _ _ _ Site (length(TablePackRows.code first))) with
 (pre:=fun s=>State.rip s=Bits.w64(o+Z.of_nat(TablePackRows.start first)) /\ True).
 - intros pol Permit;exact (pack_count pol Permit _ _ _ _ _ Go).
 - intros s [Ip _];split;[now rewrite Ip,PC|exact I].
 - intros pol RO;apply (BlockAccess.symbol_fragment perm pol bias FieldAccess.images origin text _ _ _ _ RO (BlockAccess.mapped_executable _ _) (or_introl eq_refl)).
   destruct first;BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor.
Qed.
End Pass.
