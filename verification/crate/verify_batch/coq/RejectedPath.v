(* A rejected window, from preparation's zero result to the window decision.

   The state is inside preparation after the scalar call returned an empty
   mask (offset 65), or after the decoder rejected every remaining lane
   (offset 258). One checked run unwinds preparation, clears the scatter
   lanes, writes zero at each live output index and continues with the next
   window or returns to Rust. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions Policy ByteRanges SysV BitWords.
From Machine Require sym.assembly.Instructions sym.regions.MemoryGeometry.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.Zip215 Require ScatterBytes.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require Return Image LoadedImage BatchWindow ChunkContext CallerSpills IndexStores
 BatchScalar WrapperInputs WindowRun RejectNative PublishNative ScatterNative ExitNative.
Import ListNotations. Local Open Scope Z_scope.
Local Notation writable:=Return.writable.
Local Notation store_policy:=Return.store_policy.
Local Notation output:=Return.output.
Local Notation scratch:=Return.scratch.
Local Notation sp:=Return.sp.

Definition texts pc (text:list Z) := [(pc,text);(CommonBytes.address,CommonBytes.symbol_bytes);
 (ScatterBytes.address,ScatterBytes.symbol_bytes)].
(* Preparation's saved registers and return slot, the scatter record and its
   return slot, and the five saved registers and return slot of the batch. *)
Definition readable e x := Permissions.within (Rows.frame e-48) 48 x ||
 Permissions.within (Rows.frame e+856) 80 x || Permissions.within (Rows.frame e+960) 48 x.
Definition permissions (_:Equations.policy) bias pc text e :=
 G.Permissions (BlockAccess.image_byte bias (texts pc text)) (readable e).
Definition entry (decoded:bool) := if decoded then 258 else 65.

Ltac loads := repeat match goal with
 | |- context [ByteRanges.read_word (byte ?s) ?a] => change (ByteRanges.read_word (byte s) a) with (load 8 s a) end.

Section Reject.
Context {window:BatchWindow.t}.
Variables (pol:Equations.policy) (bias pc:Z) (text:list Z) (e:State.state).
Hypotheses (site:LoadedImage.environment pol bias e)
 (code:RejectNative.bound text (ScatterBytes.address-(pc+VerifyBatch.Image.offset VerifyBatch.Image.Continue))) (exit_code:ExitNative.bound text)
 (fit:MemoryGeometry.fits64 (bias+pc) (Z.of_nat(length text))) (text_at:State.bytes_at (byte e) (bias+pc) text)
 (text_ro:forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x)
 (live:(0<BatchWindow.remaining e)%nat) (idx:Scatter.indices e).
Local Notation f:=(Rows.frame e).
Local Notation perm:=(permissions pol bias pc text e).
Local Notation pol':=(store_policy e).

Local Lemma not_writable x : ~writable e x -> State.writable pol' x=false.
Proof. intro X;apply not_true_is_false;intro W;apply X,Return.store_policy_spec,W. Qed.

Local Lemma symbol a bs : In (a,bs) (texts pc text) ->
 (a=pc /\ bs=text \/ In (a,bs) (LoadedImage.children pol)) ->
 (0<=bias+a /\ bias+a+Z.of_nat(length bs)<=2^64) /\
 (forall j,(j<length bs)%nat -> State.writable pol' (bias+a+Z.of_nat j)=false) /\
 (forall j,(j<length bs)%nat -> G.executable perm (bias+a+Z.of_nat j)=true) /\
 forall c,(forall x,~writable e x -> byte c x=byte e x) -> loaded c (bias+a) bs.
Proof.
 intros T [[-> ->]|C].
 - split;[exact fit|split;[intros j J;apply not_writable,text_ro;lia|split]].
   + intros j J;apply (BlockAccess.image_member _ _ pc text);[exact T|lia].
   + intros c K i I;unfold loaded;rewrite K by (apply text_ro;lia);apply text_at,I.
 - destruct (LoadedImage.symbols _ _ _ _ (LoadedImage.site_image site) _ _ C) as [Fit Map].
   assert (RO:forall x,bias+a<=x<bias+a+Z.of_nat(length bs) -> ~writable e x).
   { intros x X;apply (LoadedImage.immutable _ _ _ _ (LoadedImage.site_image site));left;exists a,bs;split;[exact C|exact X]. }
   split;[exact Fit|split;[intros j J;apply not_writable,RO;lia|split]].
   + intros j J;apply (BlockAccess.image_member _ _ a bs);[exact T|lia].
   + intros c K i I;unfold loaded;rewrite K by (apply RO;lia);apply Map,I.
Qed.

Local Lemma pop_value m i r : CallerSpills.saved e m -> nth_error VerifyBatch.Image.saved i=Some r ->
 ByteRanges.read_word m (sp e-8*(1+Z.of_nat i))=reg e (Instructions.gpr_nat r).
Proof.
 intros Saved N;assert (I:(i<5)%nat) by (change (i<length VerifyBatch.Image.saved)%nat;apply (proj1(nth_error_Some _ _));congruence).
 rewrite <-(Return.saved_word e i r N).
 apply read_le_ext;intros k K;apply Saved;lia.
Qed.

Local Lemma untouched c n u : (forall x,~writable e x -> byte c x=byte e x) ->
 G.run perm pol' n c=Some u -> forall x,~writable e x -> byte u x=byte e x.
Proof. intros K Run x X;rewrite (run_outside _ _ _ _ _ Run x (not_writable x X));apply K,X. Qed.

(* What the decoder and the scalar path both leave in the batch frame
   ([EligibilityFrame.context] on the core state). *)
Theorem rejected decoded u : rip u=w64(bias+PrepareNative.common+entry decoded) ->
 reg u RSP=BatchScalar.common_top pol e-104 -> (decoded=false -> reg u RAX mod 2^32=0) ->
 BatchScalar.return_slots pol bias (bias+pc) e (byte u) -> BatchScalar.saved_outputs pol e (byte u) ->
 BatchWindow.metadata e (byte u) -> BatchWindow.saved_caller e u ->
 WrapperInputs.layout e (byte u) -> (forall x,~writable e x -> byte u x=byte e x) ->
 exists n v,G.run perm pol' n u=Some v /\ WindowRun.ended (WindowRun.zero_results e) (bias+pc) e v.
Proof.
 intros PC SP Zero Slot [H13 [H14 [H12 [H15 HBX]]]] Meta [Saved BP] [Tables _] Kept.
 set (t:=u) in *.
 assert (Top:BatchScalar.common_top pol e=f-8) by (unfold BatchScalar.common_top;destruct pol;ring).
 rewrite Top in SP,H13,H14,H12,H15,HBX.
 replace (f-8-24) with (f-32) in H13 by ring;replace (f-8-32) with (f-40) in H14 by ring;
 replace (f-8-16) with (f-24) in H12 by ring;replace (f-8-40) with (f-48) in H15 by ring;
 replace (f-8-8) with (f-16) in HBX by ring;replace (f-8-104) with (f-112) in SP by ring.
 unfold BatchScalar.return_slots,BatchScalar.caller_word in Slot;loads.
 change (ByteRanges.read_word (byte t) (f-8)) with (load 8 t (f-8)) in Slot.
 change (ByteRanges.read_word (byte t) (f-32)) with (load 8 t (f-32)) in H13.
 change (ByteRanges.read_word (byte t) (f-40)) with (load 8 t (f-40)) in H14.
 change (ByteRanges.read_word (byte t) (f-24)) with (load 8 t (f-24)) in H12.
 change (ByteRanges.read_word (byte t) (f-48)) with (load 8 t (f-48)) in H15.
 change (ByteRanges.read_word (byte t) (f-16)) with (load 8 t (f-16)) in HBX.
 pose proof (LoadedImage.site_placement site) as P.
 pose proof P as B.
 destruct (Return.stack_ok _ B) as [[Lo Hi] _].
 assert (Fr:0<=f-112 /\ f+1008<2^64) by (unfold Rows.frame,Return.sp in *;lia).
 assert (Read:forall x,(f-48<=x<f \/ f+856<=x<f+936 \/ f+960<=x<f+1008) -> G.readable perm x=true).
 { intros x X;unfold permissions,readable;cbn [G.readable];rewrite !orb_true_iff.
   destruct X as [X|[X|X]];[left;left|left;right|right];apply Permissions.within_spec;lia. }
 (* Preparation's epilogue. *)
 destruct (symbol CommonBytes.address CommonBytes.symbol_bytes ltac:(cbn;tauto)
   ltac:(right;apply in_or_app;left;left;reflexivity)) as (CFit & CRO & CX & CMap).
 assert (Unwind:exists k t1,G.run perm pol' k t=Some t1 /\ PublishNative.restored (f-8) t t1 /\ reg t1 RAX mod 2^32=0).
 { destruct decoded;cbn [entry] in PC.
   - destruct (PublishNative.rejected perm pol' (bias+CommonBytes.address) (f-8) CFit CRO CX ltac:(lia)
       ltac:(intros x X;apply Read;lia) t (CMap t Kept) PC ltac:(rewrite SP;ring)) as (t1 & Run & R & AX).
     exists 8%nat,t1;rewrite AX;auto.
   - specialize (Zero eq_refl).
     destruct (RejectNative.tested perm pol' bias CFit CRO CX t (CMap t Kept) PC Zero) as (h & Run & PCh & Regs & Bytes).
     destruct (PublishNative.unwound perm pol' (bias+CommonBytes.address) (f-8) CFit CRO CX ltac:(lia)
       ltac:(intros x X;apply Read;lia) h (run_loaded _ _ _ _ _ _ _ Run (CMap t Kept) CRO) PCh
       ltac:(rewrite Regs,SP;ring)) as (t1 & Run' & R & AX).
     exists (2+7)%nat,t1;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run Run')|].
     split;[|rewrite AX,Regs;exact Zero].
     unfold PublishNative.restored in *;rewrite !(load_ext 8 h t) in R by (intros;apply Bytes).
     destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9);repeat split;try assumption.
     + rewrite R8,Regs;reflexivity.
     + intros x;rewrite R9;apply Bytes. }
 destruct Unwind as (k1 & t1 & Run1 & (QIP & QSP & QBX & Q12 & Q13 & Q14 & Q15 & QBP & Mem1) & AX1).
 replace (f-8-8) with (f-16) in QBX by ring;replace (f-8-16) with (f-24) in Q12 by ring;
 replace (f-8-24) with (f-32) in Q13 by ring;replace (f-8-32) with (f-40) in Q14 by ring;
 replace (f-8-40) with (f-48) in Q15 by ring;replace (f-8+8) with f in QSP by ring.
 rewrite Slot in QIP;rewrite H15 in Q15;rewrite H14 in Q14;rewrite H13 in Q13;rewrite H12 in Q12.
 pose proof (untouched _ _ _ Kept Run1) as Kept1.
 (* The scatter arguments. *)
 destruct (symbol pc text ltac:(cbn;tauto) ltac:(left;split;reflexivity)) as (TFit & TRO & TX & TMap).
 assert (Stack:forall x,sp e-16384<=x<sp e -> State.writable pol' x=true).
 { intros x X;apply Return.store_policy_spec;left;unfold Return.span;lia. }
 destruct (RejectNative.dispatch perm pol' (bias+pc) text (ScatterBytes.address-(pc+VerifyBatch.Image.offset VerifyBatch.Image.Continue)) f
   code TFit TRO TX ltac:(intros x X;apply Stack;unfold Rows.frame,Return.sp in *;lia)
   ltac:(intros x X;apply Stack;unfold Rows.frame,Return.sp in *;lia) ltac:(unfold Rows.frame,Return.sp in *;lia)
   t1 (TMap t1 Kept1) ltac:(rewrite QIP;f_equal) AX1 QSP)
   as (t2 & Run2 & IP2 & DI2 & SI2 & DX2 & AX2 & SP2 & Kept2 & Ret2 & Lanes2 & Mem2).
 pose proof (untouched _ _ _ Kept1 Run2) as Kept2';rewrite Q14 in SI2;rewrite Q13 in DX2.
 (* Scatter with an empty mask writes zero at each live index. *)
 destruct (symbol ScatterBytes.address ScatterBytes.symbol_bytes ltac:(cbn;tauto) ltac:(right;apply LoadedImage.scatter))
   as (SFit & SRO & SX & SMap).
 pose proof (Return.out_ok _ B) as OutFit;pose proof (Return.out_stack _ B) as OutStack.
 pose proof (Return.byte_bound e) as Bytes.
 assert (Count:Z.of_nat (Scatter.count e)=reg e RSI).
 { unfold Scatter.count;rewrite Z2Nat.id;[reflexivity|pose proof (Return.reg_range e RSI);lia]. }
 set (n:=BatchWindow.active e).
 assert (N:(0<n<=8)%nat) by (unfold n,BatchWindow.active;lia).
 assert (Pos:forall j,(j<n)%nat -> BatchWindow.index e j=Z.of_nat(Scatter.position e (BatchWindow.first+j))).
 { intros j J;unfold BatchWindow.index,Scatter.position,output_index.
   rewrite BatchWindow.own_row by (unfold n,BatchWindow.active in J;lia);rewrite Z2Nat.id;[reflexivity|].
   pose proof (ByteRanges.read_word_bound (byte e) (reg e RDI+40*Z.of_nat(BatchWindow.first+j)+32) Bytes);
   unfold BitWords.word64,descriptor in *;lia. }
 assert (Live:forall j,(j<n)%nat -> (BatchWindow.first+j<Scatter.count e)%nat).
 { intros j J;pose proof (BatchWindow.total e live);unfold n,BatchWindow.active in J;lia. }
 assert (InRange:forall j,(j<n)%nat -> 0<=BatchWindow.index e j<reg e RSI).
 { intros j J;rewrite Pos by exact J;rewrite <-Count;pose proof (proj1 idx _ (Live j J));lia. }
 assert (ScatterAt:rip t2=w64(bias+ScatterBytes.address)) by (rewrite IP2;f_equal;change (VerifyBatch.Image.offset VerifyBatch.Image.Continue) with 574;ring).
 assert (MetaCount:ScatterNative.count t2 (f+856)=Z.of_nat n).
 { unfold ScatterNative.count;replace (f+856+72) with (f+928) by ring;unfold n;rewrite <-(proj1 Meta);loads;apply load_ext;intros k K.
   rewrite Mem2 by lia;rewrite Mem1;reflexivity. }
 assert (MetaIdx:forall i,(i<n)%nat -> ScatterNative.index t2 (f+856) i=BatchWindow.index e i).
 { intros i I;rewrite <-(proj2 Meta i ltac:(lia));unfold ScatterNative.index,IndexStores.index_slot;loads.
   replace (f+856+Z.of_nat i*8+8) with (f+864+8*Z.of_nat i) by ring;apply load_ext;intros k K.
   rewrite Mem2 by lia;rewrite Mem1;reflexivity. }
 destruct (ScatterNative.scattered perm pol' (bias+ScatterBytes.address) (f+856) (f-8) (output e) (reg e RSI) 0
   SFit SRO SX ltac:(lia) ltac:(lia) ltac:(destruct OutFit;pose proof (Return.reg_range e RSI);lia)
   ltac:(intros x X;apply Read;lia) ltac:(intros x X;apply Read;lia)
   ltac:(intros x X;apply Return.store_policy_spec;right;right;unfold Return.span;lia)
   ltac:(unfold ByteRanges.disjoint,Rows.frame,Return.sp in *;lia) ltac:(unfold ByteRanges.disjoint,Rows.frame,Return.sp in *;lia)
   ltac:(lia) t2 n (SMap t2 Kept2') ScatterAt DI2 SI2 DX2 SP2 AX2 MetaCount N
   ltac:(intros i I;rewrite MetaIdx by exact I;apply InRange,I)
   ltac:(intros i j I J E;rewrite !MetaIdx in E by assumption;rewrite !Pos in E by assumption;
         pose proof (proj2 idx _ _ (Live i I) (Live j J) ltac:(lia));lia))
   as (k3 & t3 & Run3 & IP3 & SP3 & AX3 & Kept3 & Zeros3 & Mem3).
 pose proof (untouched _ _ _ Kept2' Run3) as Kept3'.
 (* The window decision. *)
 assert (R12t3:reg t3 R12=BatchWindow.next_count e).
 { rewrite Kept3,Kept2 by discriminate;exact Q12. }
 destruct (ExitNative.leave perm pol' (bias+pc) (sp e) text exit_code TFit TRO TX
   ltac:(unfold Rows.frame,Return.sp in *;lia) ltac:(intros x X;apply Read;unfold Rows.frame,Return.sp in *;lia)
   t3 (TMap t3 Kept3') ltac:(rewrite IP3,Ret2;reflexivity) ltac:(rewrite SP3;unfold Rows.frame,Return.sp;ring))
   as (k4 & u4 & Run4 & Mem4 & AX4 & BP4 & Out4).
 pose proof (untouched _ _ _ Kept3' Run4) as Kept4.
 exists (k1+8+k3+k4)%nat,u4.
 split.
 { exact (Permissions.run_append _ _ _ _ _ _ _ (Permissions.run_append _ _ _ _ _ _ _ (Permissions.run_append _ _ _ _ _ _ _ Run1 Run2) Run3) Run4). }
 (* Bytes the window keeps. *)
 assert (Out:forall j,(j<n)%nat -> output e+ScatterNative.index t2 (f+856) j=output e+BatchWindow.index e j)
   by (intros j J;rewrite MetaIdx by exact J;reflexivity).
 assert (Stays:forall x,(forall j,(j<n)%nat -> x<>output e+BatchWindow.index e j) ->
   (x<f-8 \/ f<=x<f+856 \/ f+864<=x) -> byte u4 x=byte t x).
 { intros x X Y;rewrite Mem4,Mem3 by (intros i I;rewrite Out by exact I;apply X,I);rewrite Mem2 by exact Y;apply Mem1. }
 assert (Protected:forall x,BatchWindow.protected e x -> byte u4 x=byte t x).
 { intros x X;apply Stays.
   - intros j J E;destruct (BatchWindow.cases _ _ X) as [S|(_ & O & i & I & ->)].
     + pose proof (InRange j J);unfold BatchWindow.stack_slot,ByteRanges.disjoint in *;lia.
     + rewrite Pos in E by exact J;assert (Same:Scatter.position e i=Scatter.position e (BatchWindow.first+j)) by lia.
       pose proof (proj2 idx i (BatchWindow.first+j)%nat ltac:(pose proof (BatchWindow.total e live);lia) (Live j J) Same);lia.
   - destruct (BatchWindow.cases _ _ X) as [S|(_ & O & i & I & ->)].
     + unfold BatchWindow.stack_slot,Rows.frame,Return.sp in *;lia.
     + pose proof (proj1 idx i ltac:(pose proof (BatchWindow.total e live);lia)).
       unfold ByteRanges.disjoint,Rows.frame,Return.sp in *;lia. }
 assert (Frame:BatchWindow.saved e (byte u4)) by (intros x X;rewrite Protected by exact X;apply Saved,X).
 assert (Spill:CallerSpills.saved e (byte t)) by (apply BatchWindow.raw_saved,Saved).
 assert (Slot8:forall i r,nth_error VerifyBatch.Image.saved i=Some r -> load 8 t3 (sp e-8*(1+Z.of_nat i))=reg e (Instructions.gpr_nat r)).
 { intros i r Nth;rewrite <-(pop_value (byte t) i r Spill Nth);loads;apply load_ext;intros k K.
   assert (I:(i<5)%nat) by (change (i<length VerifyBatch.Image.saved)%nat;apply (proj1(nth_error_Some _ _));rewrite Nth;discriminate).
   rewrite Mem3,Mem2,Mem1;[reflexivity|unfold Rows.frame,Return.sp;lia|].
   intros j J E;rewrite Out in E by exact J;pose proof (InRange j J);unfold ByteRanges.disjoint,Return.sp in *;lia. }
 assert (Left:BatchWindow.next_count e=Z.of_nat(BatchWindow.remaining e-8)) by (apply BatchWindow.live_count).
 assert (HBP:reg u4 RBP=reg e RBP).
 { rewrite BP4,Kept3,Kept2 by discriminate;rewrite QBP;exact BP. }
 assert (Run1':reg t3 RAX mod 2^32=?0=false) by (rewrite AX3;reflexivity).
 unfold ExitNative.stopping,ExitNative.restored in Out4;rewrite Run1',R12t3,Left in Out4;cbn [orb] in Out4.
 split;[exact Kept4|split;[rewrite AX4;exact AX3|split]].
 { intros j J;rewrite Mem4,<-Pos by (unfold n,BatchWindow.active;lia);rewrite <-Out by (unfold n,BatchWindow.active;lia).
   rewrite Zeros3 by (unfold n,BatchWindow.active;lia);unfold ScatterNative.value;rewrite Z.div_0_l by (apply Z.pow_nonzero;lia).
   rewrite Z.land_0_r;reflexivity. }
 destruct (Nat.leb_spec (BatchWindow.remaining e) 8) as [Last|More].
 - left;split;[exact Last|].
   replace (Z.of_nat (BatchWindow.remaining e-8)=?0) with true in Out4 by (symmetry;apply Z.eqb_eq;lia).
   destruct Out4 as (IP4 & SP4 & YBX & Y12 & Y13 & Y14 & Y15).
   assert (Abi:WindowRun.returned e u4).
   { split;[|split].
     - rewrite IP4,<-w64_load8;f_equal;loads.
       apply read_le_ext;intros k K;apply Kept3';unfold writable,Return.span;intros [H|[H|H]];
         [unfold Return.sp in *;lia|destruct (Return.scratch_stack _ B)|destruct OutStack];unfold Return.sp in *;lia.
     - exact SP4.
     - intros r R;cbn in R.
       destruct R as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
       + change (reg u4 RBX=reg e RBX);rewrite YBX;replace (sp e-8) with (sp e-8*(1+Z.of_nat 0)) by (cbn;ring);exact (Slot8 0%nat 3%nat eq_refl).
       + change (reg u4 RBP=reg e RBP);exact HBP.
       + change (reg u4 R12=reg e R12);rewrite Y12;replace (sp e-16) with (sp e-8*(1+Z.of_nat 1)) by (cbn;ring);exact (Slot8 1%nat 12%nat eq_refl).
       + change (reg u4 R13=reg e R13);rewrite Y13;replace (sp e-24) with (sp e-8*(1+Z.of_nat 2)) by (cbn;ring);exact (Slot8 2%nat 13%nat eq_refl).
       + change (reg u4 R14=reg e R14);rewrite Y14;replace (sp e-32) with (sp e-8*(1+Z.of_nat 3)) by (cbn;ring);exact (Slot8 3%nat 14%nat eq_refl).
       + change (reg u4 R15=reg e R15);rewrite Y15;replace (sp e-40) with (sp e-8*(1+Z.of_nat 4)) by (cbn;ring);exact (Slot8 4%nat 15%nat eq_refl). }
   unfold WindowRun.final_frame;destruct BatchWindow.first;[exact Abi|exact (conj Abi Frame)].
 - right;split;[exact More|].
   replace (Z.of_nat (BatchWindow.remaining e-8)=?0) with false in Out4 by (symmetry;apply Z.eqb_neq;lia).
   destruct Out4 as (IP4 & _ & Same4).
   split;[rewrite IP4;reflexivity|split;[rewrite Same4,SP3;ring|split;[rewrite Same4,R12t3;exact Left|split]]].
   + split;[exact Frame|change (reg u4 RBP=reg e RBP);exact HBP].
   + constructor.
     * change (reg u4 R15=scratch e /\ reg u4 R13=reg e RSI /\ reg u4 R14=output e).
       rewrite !Same4,!Kept3,!Kept2 by discriminate;split;[exact Q15|split;[exact Q13|exact Q14]].
     * change (BatchWindow.next_descriptor e (reg u4 RBX));rewrite Same4,Kept3,Kept2 by discriminate;rewrite QBX;exact HBX.
     * destruct Tables as [T8 T9];split;loads;[rewrite <-T8|rewrite <-T9];loads;apply load_ext;intros k K;
         rewrite Mem4,Mem3,Mem2,Mem1;try reflexivity;try (unfold Rows.frame in *;lia);
         intros j J E;rewrite Out in E by exact J;pose proof (InRange j J);unfold ByteRanges.disjoint,Rows.frame,Return.sp in *;lia.
Qed.
End Reject.
