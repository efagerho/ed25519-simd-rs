(* The whole ladder on the caller's core state: prologue, staging of the top
   pair, seed, the three top calls, 31 rounds and the epilogue, as one run
   under the contract's permissions and store policy. The staging and ladder
   step contracts are the callees' own. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core Require Access.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy Symbolic.
From Machine.core.theory Require Permissions SysV ByteRanges.
From Machine Require Import sym.regions.MemoryGeometry.
From ProofArithmetic Require Import Radix.
From Curve25519.group Require Import Affine Representation DoubleScalar.
From Ed25519Simd Require Import Wide51 PointResults.
From Ed25519Simd.Double4 Require Audit Object.
From Ed25519Simd.CachedAdd Require Audit Object.
From Ed25519Simd.StageRound Require Audit ObjectBytes.
From Ed25519Simd.LadderStep Require Audit LinkedBytes Callees.
From Ed25519Simd.FullLadder Require Import LinkedBytes Operands Accumulator Audit RoundNative LoopNative.
From Ed25519Simd.FullLadder Require Frame EntryNative StageCall SeedNative TopNative Seed.
Import ListNotations. Local Open Scope Z_scope.
Module SA := Ed25519Simd.StageRound.Audit.
Local Notation code:=LinkedBytes.symbol_bytes.
Local Notation stage_bytes:=Ed25519Simd.StageRound.ObjectBytes.symbol_bytes.

Lemma call_targets : L.double4_pc=entry_pc+776-20040 /\ L.cached_pc=entry_pc+802-15714.
Proof. vm_compute;split;reflexivity. Qed.
Lemma entry_base c : EntryNative.base (reg c RSP)=base_of c.
Proof. unfold EntryNative.base,base_of,staging,pad_of;ring. Qed.

Local Ltac fin := rewrite ?w64_small by lia;first [reflexivity|lia].

Section Call.
Variables (slide:Z) (c:state) (full:bool) (B:point) (A:nat->point).
Local Notation o:=(slide+entry_pc).
Local Notation top:=(reg c RSP).
Local Notation pt:=(reg c RDI).
Local Notation base:=(base_of c).
Local Notation perm:=(permissions slide c).
Local Notation pol:=(store_policy c).
Hypotheses (stage:SA.native stage_bytes) (step:LA.ladder_contract)
 (PC:rip c=w64(slide+entry_pc)) (Texts:forall a bs,In (a,bs) texts -> loaded c (slide+a) bs)
 (P:placement slide c) (Mode:reg c R9=bits full) (Fits:forall a n,In (a,n) (external_ranges c) -> fits64 a n)
 (Digits:signed_digits c) (Tables:valid_tables c B A).

Local Lemma still_loaded k s t : G.run perm pol k s=Some t -> (forall a bs,In (a,bs) texts -> loaded s (slide+a) bs) ->
 forall a bs,In (a,bs) texts -> loaded t (slide+a) bs.
Proof. intros R M a bs I;exact (run_loaded _ _ _ _ _ _ _ R (M _ _ I) (Frame.text_ro _ _ P _ _ I)). Qed.
Local Lemma still_sources k s t : G.run perm pol k s=Some t ->
 (forall a m x,In (a,m) (external_ranges c) -> a<=x<a+m -> byte s x=byte c x) ->
 forall a m x,In (a,m) (external_ranges c) -> a<=x<a+m -> byte t x=byte c x.
Proof.
 intros R S a m x I X;rewrite (run_outside _ _ _ _ _ R);[exact (S _ _ _ I X)|].
 apply Bool.not_true_is_false;intro W;exact (Frame.external_away _ _ P _ _ _ I X (Frame.written c x W)).
Qed.

Theorem call : exists n t,G.run perm pol n c=Some t /\ SysV.returns_to c t /\
 let out:=ByteRanges.buffer_words (byte t) pt in strict out /\
 (forall j,(j<8)%nat -> represents_point full (point_values out j)
   (combination (number 16 (digit_list c RCX j)) (number 16 (digit_list c R8 j)) B (A j))) /\
 (full=false -> zero_t out).
Proof.
 pose proof (Frame.stack _ _ P) as Top;pose proof (Frame.pad _ _ P) as Pad;pose proof (Frame.base_value c) as BV.
 pose proof (Frame.aligned _ _ P) as BA;pose proof (Frame.point _ _ P) as PT;pose proof (Frame.base_range _ _ P) as BR.
 pose proof (Frame.read_stack slide c) as RS;pose proof (Frame.write_stack c) as WS.
 pose proof (Frame.read_point slide c) as RP;pose proof (Frame.write_point c) as WP.
 assert (Own:In (entry_pc,code) texts) by (left;reflexivity).
 assert (StageText:In (stage_pc,stage_bytes) texts) by (right;left;reflexivity).
 assert (DText:In (L.double4_pc,Callees.doubling_bytes) texts) by (do 3 right;left;reflexivity).
 assert (AText:In (L.cached_pc,Callees.addition_bytes) texts) by (do 4 right;left;reflexivity).
 pose proof (Frame.text_fit _ _ P _ _ Own) as Fit;pose proof (Frame.text_ro _ _ P _ _ Own) as RO.
 assert (X:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
   by (intros j J;apply (Frame.text_exec slide c _ _ Own);lia).
 assert (Len:Z.of_nat(length code)=895) by reflexivity.
 pose proof (Frame.text_fit _ _ P _ _ StageText) as SFit.
 assert (SLen:0<Z.of_nat(length stage_bytes)) by (vm_compute;reflexivity).
 destruct PT as (PT0 & PT1 & PA & PS).
 (* prologue *)
 destruct (EntryNative.entered slide top perm pol Fit RO X ltac:(lia) ltac:(lia) WS c (Texts _ _ Own)
   ltac:(rewrite PC;f_equal;ring) eq_refl) as (t1 & Run1 & P1 & S1 & D1 & BP1 & BX1 & R12_1 & R13_1 & R14_1 & N1 &
   I1 & X1 & C1 & A1 & R15_1 & L1 & Chal1 & Flag1 & SBP & SBX & S12 & S13 & S14 & S15 & B1).
 rewrite entry_base in *.
 pose proof (still_loaded _ _ _ Run1 Texts) as T1.
 assert (Src1:forall a m x,In (a,m) (external_ranges c) -> a<=x<a+m -> byte t1 x=byte c x)
   by (apply (still_sources _ _ _ Run1);reflexivity).
 apply (chain _ _ _ _ _ _ Run1).
 (* first staging, pair 31 *)
 destruct (loaded_images _ _ P _ _ (Frame.text_image _ _ StageText)) as [_ [_ SD]].
 assert (Ext:forall a m,In (a,m) (external_ranges c) -> 0<=a /\ a+m<=2^64 /\ (a+m<=base-8 \/ base+3520<=a)).
 { intros a m I;destruct (Fits _ _ I);destruct (source_regions _ _ P _ _ I) as [_ D];unfold ByteRanges.disjoint in D;lia. }
 destruct (StageCall.staged (slide+stage_pc) base c perm pol stage SFit
   (Frame.text_exec slide c _ _ StageText) ltac:(lia) BA ltac:(unfold ByteRanges.disjoint in SD;lia) Ext
   (Frame.read_external slide c) ltac:(intros x Y;apply RS;lia) ltac:(intros x Y;apply WS;lia) Digits
   31 t1 ltac:(lia) S1 D1 I1 X1 C1 A1 N1 Src1 (T1 _ _ StageText) P1) as (k2 & t2 & Run2 & Back2 & S2 & Saved2 & Out2 & Rows2).
 pose proof (still_loaded _ _ _ Run2 T1) as T2;pose proof (still_sources _ _ _ Run2 Src1) as Src2.
 apply (chain _ _ _ _ _ _ Run2).
 assert (P2:rip t2=w64(o+54)) by (rewrite Back2,L1;fin).
 assert (K2:forall g,In g SysV.callee_saved -> reg t2 g=reg t1 g) by exact Saved2.
 (* seed *)
 destruct (SeedNative.seeded perm pol o Fit RO X t2 pt base (T2 _ _ Own) P2
   ltac:(rewrite K2 by (cbn;tauto);exact BX1) S2 PA BA ltac:(lia) ltac:(lia) ltac:(lia)
   RP ltac:(intros x Y;apply RS;lia) WP) as (t3 & Run3 & P3 & Seeded).
 pose proof (still_loaded _ _ _ Run3 T2) as T3;pose proof (still_sources _ _ _ Run3 Src2) as Src3.
 apply (chain _ _ _ _ _ _ Run3).
 assert (Input:forall j i,(j<8)%nat -> (i<20)%nat ->
   SeedNative.input base t2 j i=table_row c j false (weight c j 31 S.Odd) i).
 { intros j i J I;unfold SeedNative.input;change false with (affine S.Odd);rewrite <-(Rows2 S.Odd i j I J);f_equal;cbn [SA.first_row];lia. }
 assert (Legal:forall n k j,(n<32)%nat -> (j<8)%nat -> legal_index (affine k) (weight c j n k)) by (intros;apply legal_weight;auto).
 assert (SeedMath:loose_xyz (words t3 pt) /\ seeded_xyz (words t3 pt) (fun j=>operand_point c B A j 31 S.Odd) /\
   zero_t (words t3 pt)).
 { apply (seed_rows _ (SeedNative.input base t2) (SeedNative.initial pt t2)).
   - intros i j I J;unfold cell;rewrite words_load,<-(SeedNative.rows _ _ _ _ Seeded j i J I);f_equal;lia.
   - intros j J i I;rewrite Input by assumption;apply (proj1 (Tables j false _ J (Legal 31%nat S.Odd j ltac:(lia) J))),I.
   - intros j J;rewrite (seed_cache _ _ (fun i I=>Input j i J I)).
     exact (proj2 (Tables j false _ J (Legal 31%nat S.Odd j ltac:(lia) J))). }
 destruct SeedMath as (Loose3 & Odd3 & _).
 assert (K3:forall g,g<>RAX -> reg t3 g=reg t2 g) by exact (SeedNative.kept _ _ _ _ Seeded).
 assert (B3:forall x,~(pt<=x<pt+1280) -> byte t3 x=byte t2 x) by exact (SeedNative.outside _ _ _ _ Seeded).
 (* the three top calls *)
 destruct call_targets as [DT AT].
 pose proof (Frame.text_fit _ _ P _ _ DText) as DFit;pose proof (Frame.text_fit _ _ P _ _ AText) as AFit.
 destruct (loaded_images _ _ P _ _ (Frame.text_image _ _ DText)) as [_ [DP DS]].
 destruct (loaded_images _ _ P _ _ (Frame.text_image _ _ AText)) as [_ [AP AS]].
 pose proof (direct_code _ _ _ (child_layout _ _ P)) as Sites.
 destruct (Sites 776 _ _ ltac:(left;reflexivity)) as [_ DBack].
 assert (ABack:forall off,off=802 \/ off=822 -> ~(slide+L.cached_pc<=o+off<slide+L.cached_pc+Z.of_nat(length Callees.addition_bytes))).
 { intros off [-> | ->];[apply (Sites 802 L.cached_pc Callees.asize);right;left;reflexivity|
     apply (Sites 822 L.cached_pc Callees.asize);do 2 right;left;reflexivity]. }
 unfold ByteRanges.disjoint in DP,DS,AP,AS.
 pose proof (TopNative.double o (slide+L.double4_pc) (slide+L.cached_pc) pt base Callees.doubling_bytes Callees.addition_bytes
   perm pol Fit RO X DFit (Frame.text_ro _ _ P _ _ DText) (Frame.text_exec slide c _ _ DText)
   AFit (Frame.text_ro _ _ P _ _ AText) (Frame.text_exec slide c _ _ AText)
   (Double4.Audit.core_return _ Double4.Object.assembled_double4_correct)
   (CachedAdd.Audit.core_return _ CachedAdd.Object.assembled_cached_add_correct)
   ltac:(lia) ltac:(lia) BA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   DBack ABack RP ltac:(intros x Y;apply RS;lia) WP ltac:(intros x Y;apply WS;lia)) as Double.
 pose proof (TopNative.add o (slide+L.double4_pc) (slide+L.cached_pc) pt base Callees.doubling_bytes Callees.addition_bytes
   perm pol Fit RO X DFit (Frame.text_ro _ _ P _ _ DText) (Frame.text_exec slide c _ _ DText)
   AFit (Frame.text_ro _ _ P _ _ AText) (Frame.text_exec slide c _ _ AText)
   (Double4.Audit.core_return _ Double4.Object.assembled_double4_correct)
   (CachedAdd.Audit.core_return _ CachedAdd.Object.assembled_cached_add_correct)
   ltac:(lia) ltac:(lia) BA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   DBack ABack RP ltac:(intros x Y;apply RS;lia) WP ltac:(intros x Y;apply WS;lia)) as Add.
 assert (BX3:reg t3 RBX=pt) by (rewrite K3,K2 by (discriminate || cbn;tauto);exact BX1).
 assert (SP3:reg t3 RSP=base) by (rewrite K3 by discriminate;exact S2).
 destruct (Double t3 (T3 _ _ Own) (T3 _ _ DText) P3 BX3 SP3) as (k4 & t4 & Run4 & P4 & (SP4 & K4 & B4) & Dbl).
 pose proof (still_loaded _ _ _ Run4 T3) as T4;pose proof (still_sources _ _ _ Run4 Src3) as Src4.
 apply (chain _ _ _ _ _ _ Run4).
 assert (BX4:reg t4 RBX=pt) by (rewrite K4 by (cbn;tauto);exact BX3).
 destruct (Add true t4 (T4 _ _ Own) (T4 _ _ AText) P4 BX4 SP4) as (k5 & t5 & Run5 & P5 & (SP5 & K5 & B5) & Aff).
 pose proof (still_loaded _ _ _ Run5 T4) as T5;pose proof (still_sources _ _ _ Run5 Src4) as Src5.
 apply (chain _ _ _ _ _ _ Run5).
 assert (BX5:reg t5 RBX=pt) by (rewrite K5 by (cbn;tauto);exact BX4).
 destruct (Add false t5 (T5 _ _ Own) (T5 _ _ AText) P5 BX5 SP5) as (k6 & t6 & Run6 & P6 & (SP6 & K6 & B6) & Evn).
 pose proof (still_loaded _ _ _ Run6 T5) as T6;pose proof (still_sources _ _ _ Run6 Src5) as Src6.
 apply (chain _ _ _ _ _ _ Run6).
 (* what the top pair computes *)
 assert (Kept:forall t,(forall x,~(pt<=x<pt+1280) -> ~(base-1360<=x<base) -> byte t x=byte t2 x) ->
   forall k i j,(i<SA.columns k)%nat -> (j<8)%nat ->
   cell (words t (base+64*Z.of_nat(SA.first_row k))) i j=table_row c j (affine k) (weight c j 31 k) i).
 { intros t Kt k i j I J;unfold cell;rewrite words_load,<-(Rows2 k i j I J).
   rewrite <-(load_ext 8 t2 t);[f_equal;rewrite Nat2Z.inj_add,Nat2Z.inj_add,Nat2Z.inj_mul;lia|].
   intros b Bb;rewrite Kt;[reflexivity| |];destruct k;cbn [SA.first_row SA.columns] in *;lia. }
 assert (Ops:forall t,(forall x,~(pt<=x<pt+1280) -> ~(base-1360<=x<base) -> byte t x=byte t2 x) -> forall k,
   cache_bounds (affine k) (words t (base+64*Z.of_nat(SA.first_row k))) /\ forall j,(j<8)%nat ->
   represents_cache (cache_values (affine k) (words t (base+64*Z.of_nat(SA.first_row k))) j) (operand_point c B A j 31 k)).
 { intros t Kt k;apply (selected_words c B A 31 k _ Tables (fun j J=>Legal 31%nat k j ltac:(lia) J)).
   intros i j I J;apply (Kept t Kt);[destruct k;exact I|exact J]. }
 assert (K4':forall x,~(pt<=x<pt+1280) -> ~(base-1360<=x<base) -> byte t4 x=byte t2 x)
   by (intros x Y Z;rewrite B4,B3 by lia;reflexivity).
 assert (K5':forall x,~(pt<=x<pt+1280) -> ~(base-1360<=x<base) -> byte t5 x=byte t2 x)
   by (intros x Y Z;rewrite B5,K4' by lia;reflexivity).
 destruct (Ops t4 K4' S.Base) as [BB BRp];destruct (Ops t5 K5' S.Even) as [EB ER].
 cbn [affine SA.first_row] in BB,BRp,EB,ER;change (64*Z.of_nat 20) with 1280 in BB,BRp;change (64*Z.of_nat 35) with 2240 in EB,ER.
 destruct (first_double false (words t3 pt) (words t4 pt) _ Dbl Loose3 Odd3) as [DB DQ].
 destruct (point_add false true true (words t4 pt) (words t4 (base+1280)) (words t5 pt) _ _ Aff (handoff_bounds _ _ DB) BB DQ BRp) as [AB AQ].
 destruct (point_add false false false (words t5 pt) (words t5 (base+2240)) (words t6 pt) _ _ Evn (handoff_bounds _ _ AB) EB AQ ER) as [QB QQ].
 (* the counter starts at 31 *)
 assert (Start:exists t7,G.run perm pol 1 t6=Some t7 /\ rip t7=w64(o+828) /\ reg t7 R15=31 /\
   (forall g,g<>R15 -> reg t7 g=reg t6 g) /\ (forall x,byte t7 x=byte t6 x)).
 { cbn in P6;symbolic (T6 _ _ Own) Fit RO X (proj1 LoopNative.blocks).
   all: try (intros g G;sym_eval;reflexivity).
   all: intros x;sym_eval;reflexivity. }
 destruct Start as (t7 & Run7 & P7 & N7 & K7 & B7).
 pose proof (still_loaded _ _ _ Run7 T6) as T7;pose proof (still_sources _ _ _ Run7 Src6) as Src7.
 apply (chain _ _ _ _ _ _ Run7).
 assert (Saved7:forall g,In g SysV.callee_saved -> g<>R15 -> reg t7 g=reg t1 g).
 { intros g G N;rewrite K7,K6,K5,K4,K3,K2 by (assumption || (intros ->;cbn in G;intuition discriminate));reflexivity. }
 assert (K7':forall x,~(pt<=x<pt+1280) -> ~(base-1360<=x<base+3520) -> byte t7 x=byte t1 x)
   by (intros x Y Z;rewrite B7,B6,K5',Out2 by lia;reflexivity).
 assert (Slot:forall y,top-64<=y -> y+8<=top+8 -> load 8 t7 y=load 8 t1 y)
   by (intros y L H;apply load_ext;intros b Bb;apply K7';lia).
 assert (W7:forall i,(i<160)%nat -> words t7 pt i=words t6 pt i) by (intros i I;rewrite !words_load;apply load_ext;intros;apply B7).
 assert (Head:head slide c B A 30 t7).
 { constructor.
   - exact P7.
   - rewrite K7,SP6 by discriminate;reflexivity.
   - rewrite Saved7 by (cbn;tauto || discriminate);exact BP1.
   - rewrite Saved7 by (cbn;tauto || discriminate);exact BX1.
   - rewrite Saved7 by (cbn;tauto || discriminate);exact R12_1.
   - rewrite Saved7 by (cbn;tauto || discriminate);exact R13_1.
   - rewrite Saved7 by (cbn;tauto || discriminate);exact R14_1.
   - rewrite N7;reflexivity.
   - rewrite Slot by lia;exact Chal1.
   - rewrite Slot by lia;exact Flag1.
   - exact T7.
   - exact Src7.
   - intros cc j Cc J i Ii;unfold cell;rewrite W7 by lia;exact (QB cc j Cc J i Ii).
   - intros j J;rewrite (point_values_ext _ _ _ W7 J);specialize (QQ j J);apply proj1 in QQ.
     unfold operand_point,affine,weight in QQ;cbn iota in QQ;exact QQ. }
 destruct (LoopNative.rounds slide c B A full P
   (RoundNative.round slide c B A full P Mode Fits Digits Tables stage step) 30 t7 ltac:(lia) Head)
   as (k8 & t8 & Run8 & P8 & SP8 & BP8 & K8 & Strict8 & Value8 & Zero8).
 apply (chain _ _ _ _ _ _ Run8).
 destruct (LoopNative.returned slide c P t8 (still_loaded _ _ _ Run8 T7 _ _ Own) P8 BP8)
   as (t9 & Run9 & P9 & SP9 & R15_9 & R14_9 & R13_9 & R12_9 & RBX9 & RBP9 & B9).
 exists 8%nat,t9;split;[exact Run9|].
 assert (Slot8:forall y,top-64<=y -> y+8<=top+8 -> load 8 t8 y=load 8 t1 y).
 { intros y L H;rewrite <-Slot by lia;apply load_ext;intros b Bb;apply K8;lia. }
 assert (W9:forall i,words t9 pt i=words t8 pt i) by (intros i;rewrite !words_load;apply load_ext;intros;apply B9).
 split;[split;[|split]|].
 - rewrite P9,Slot8 by lia;apply load_ext;intros b Bb;apply B1;lia.
 - rewrite SP9;reflexivity.
 - intros g G;apply SysV.saved_number in G;cbn [SysV.callee_saved In] in G.
   repeat destruct G as [<-|G];try contradiction;
   [rewrite RBX9,Slot8,SBX|rewrite RBP9,Slot8,SBP|rewrite R12_9,Slot8,S12|rewrite R13_9,Slot8,S13|
    rewrite R14_9,Slot8,S14|rewrite R15_9,Slot8,S15];reflexivity || lia.
 - cbv zeta;split;[|split].
   + intros cc j Cc J i Ii;unfold cell;change (ByteRanges.buffer_words (byte t9) pt) with (words t9 pt);rewrite W9;exact (Strict8 cc j Cc J i Ii).
   + intros j J;change (ByteRanges.buffer_words (byte t9) pt) with (words t9 pt).
     rewrite (point_values_ext _ _ _ (fun i _=>W9 i) J),<-accumulated_value;exact (Value8 j J).
   + intros F i j I J;unfold cell;change (ByteRanges.buffer_words (byte t9) pt) with (words t9 pt);rewrite W9;exact (Zero8 F i j I J).
Qed.
End Call.
