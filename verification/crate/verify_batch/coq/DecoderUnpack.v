From Coq Require Import List ZArith Znumtheory Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.assembly.QwordRegister sym.cursors.ScalarBytes sym.cursors.LinkedCalls
 sym.regions.WordBounds sym.cursors.WordSemantics sym.cursors.InstructionRoute sym.cursors.LinkedRun sym.cursors.MappedFetch
 sym.regions.MemoryGeometry sym.regions.ByteMemory core.theory.WriteTrace.
From Machine Require sym.masks.MaskTransfer.
From Machine.core Require Encode.
From Ed25519Simd.routes Require QwordBlock.
From Ed25519Simd.Decode Require Unpack.
From Curve25519 Require Radix51Digits.
From Ed25519Simd.VerifyBatch Require DecoderWords DecoderFrame.
Import ListNotations. Local Open Scope Z_scope.

Definition take_signs p ks :=
 match MaskTransfer.tick (MaskTransfer.Signs 2 6) p ks with
 | Some (q,updated)=>MaskTransfer.tick (MaskTransfer.ToEax 2) q updated
 | None=>None end.
Lemma signs o p ks : ip p=o+355 -> fits64 o (Z.of_nat(length DecoderFrame.code)) ->
 mapped (mem(machine p)) o DecoderFrame.code ->
 exists q updated,take_signs p ks=Some(q,updated) /\ ip q=o+365 /\ log q=log p /\
 mem(machine q)=mem(machine p) /\ vectors(machine q)=vectors(machine p) /\
 (forall r,r<>0%nat -> regs(machine q) r=regs(machine p) r) /\
 (forall j,updated 2%nat j=MaskTransfer.sign_bits (machine p) 6%nat j) /\
 0<=regs(machine q) 0%nat<256 /\ forall j,(j<8)%nat ->
 Z.testbit (regs(machine q) 0%nat) (Z.of_nat j)=Z.testbit (vectors(machine p) j 6%nat) 63.
Proof.
 intros PC [Lo Hi] Map;change (Z.of_nat(length DecoderFrame.code)) with 2984 in Hi.
 set (m:=mem(machine p)) in *;set (a:=MaskTransfer.Signs 2 6);set (b:=MaskTransfer.ToEax 2).
 assert (A:mapped m (ip p) (Encode.encode a)).
 { rewrite PC;exact (MaskTransfer.subimage _ _ _ 355 (Encode.encode a) Map ltac:(change (361<=2984)%nat;lia) ltac:(vm_compute;reflexivity)). }
 unfold take_signs;fold a b;rewrite (MaskTransfer.fetched a p ks eq_refl A ltac:(change (MemoryGeometry.fits64 (ip p) 6);rewrite PC;unfold MemoryGeometry.fits64;lia));cbn [a MaskTransfer.Signs MaskTransfer.effect].
 set (q:=Cursor _ _ _ _).
 assert (Middle:ip q=o+361).
 { unfold q;cbn [ip];rewrite PC;change (word(o+355+6)=o+361);rewrite word_fits by (unfold word64;lia);ring. }
 assert (B:mapped (mem(machine q)) (ip q) (Encode.encode b)).
 { rewrite Middle;exact (MaskTransfer.subimage _ _ _ 361 (Encode.encode b) Map ltac:(change (365<=2984)%nat;lia) ltac:(vm_compute;reflexivity)). }
 rewrite (MaskTransfer.fetched b q _ eq_refl B ltac:(change (MemoryGeometry.fits64 (ip q) 4);rewrite Middle;unfold MemoryGeometry.fits64;lia));unfold b,MaskTransfer.ToEax;
 rewrite MaskTransfer.effect_ToGpr by lia;do 2 eexists;split;[reflexivity|].
 cbn [ip log regs set set_regs machine with_words put Nat.eqb];unfold q;
 cbn [cpu_state ip machine log regs vectors mem set set_regs put Nat.eqb];rewrite PC.
 split;[change (word(word(o+355+6)+4)=o+365);rewrite (word_fits (o+355+6)),word_fits by (unfold word64;lia);ring|].
 split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]. split.
 - intros r R;unfold put;now rewrite (proj2(Nat.eqb_neq 0 r) ltac:(lia)).
 - split;[intros;reflexivity|exact (MaskTransfer.sign_word _ _)].
Qed.

Import QwordBlock.
Definition ops : list operation :=
 [Arithmetic(Shr 1 0 51);Arithmetic(Shl 5 4 13);BitOr 1 1 5;
  Arithmetic(Shr 4 4 38);Arithmetic(Shl 5 2 26);BitOr 4 4 5;
  Arithmetic(Shr 3 2 25);Arithmetic(Shl 5 6 39);BitOr 3 3 5;
  Arithmetic(And 2 4 29);Arithmetic(Shr 4 6 12);
  Arithmetic(And 0 0 29);Arithmetic(And 1 1 29);Arithmetic(And 3 3 29);Arithmetic(And 4 4 29)].
Lemma bound : linked DecoderFrame.code (route 365 ops).
Proof. InstructionRoute.certify_linked. Qed.

Lemma word_mask x : Unpack.masked (word x)=Unpack.masked x.
Proof. unfold Unpack.masked,word;rewrite !Z.land_ones by lia.
 symmetry;apply Zmod_div_mod;[lia|lia|exists 8192;reflexivity].
Qed.
Lemma limbs o s c flat (source:nat->Z) :
 (forall j,(j<8)%nat -> vectors s j 29%nat=Z.ones 51) ->
 (forall j w,(j<8)%nat -> (w<4)%nat -> vectors s j (DecoderWords.result_reg w)=Unpack.qword flat (source j) w 0%nat) ->
 exists v,run 15 (ScalarBytes.fetch o DecoderFrame.code) (State (Running 365) s c)=Some(State (Running 462) v c,[]) /\
 regs v=regs s /\ mem v=mem s /\ (forall j i,(i<4)%nat -> vectors v j (28+i)%nat=vectors s j (28+i)%nat) /\ forall j i,(j<8)%nat -> (i<5)%nat ->
 vectors v j i=Unpack.unpack flat (source j) 0%nat i.
Proof.
 intros Mask Words;destruct (execute o _ _ _ s c bound eq_refl) as [v [Run [Regs [Mem [_ Values]]]]].
 exists v;split;[exact Run|split;[exact Regs|split;[exact Mem|]]].
 split;[intros j i I;rewrite Values;destruct i as [|[|[|[|i]]]];try lia;reflexivity|].
 intros j i J I;pose proof(Words j 0%nat J ltac:(lia)) as A;pose proof(Words j 1%nat J ltac:(lia)) as B;
 pose proof(Words j 2%nat J ltac:(lia)) as C;pose proof(Words j 3%nat J ltac:(lia)) as D.
 change (DecoderWords.result_reg 0) with 0%nat in A;change (DecoderWords.result_reg 1) with 4%nat in B;
 change (DecoderWords.result_reg 2) with 2%nat in C;change (DecoderWords.result_reg 3) with 6%nat in D.
 rewrite Values;destruct i as [|[|[|[|[|i]]]]];try lia.
 all: cbv beta iota zeta delta [ops lane lane_step bits operand_bits Instructions.destination Step.vbin_lane Instructions.Shr Instructions.Shl Instructions.And put Nat.eqb Unpack.unpack Radix51Digits.five];
   rewrite ?A,?B,?C,?D,(Mask j J);
   unfold Unpack.splice;first [apply word_mask|reflexivity].
Qed.
