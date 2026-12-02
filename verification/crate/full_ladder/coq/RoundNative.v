(* One round of the main loop: stage pair [n], call the ladder step on the
   accumulator and the staged operands, count down and branch. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core Require Access.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Policy Symbolic.
From Machine.core.theory Require Permissions SysV ByteRanges Octets.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine Require sym.regions.RegionAccess sym.regions.RegionCore.
From Curve25519.group Require Import Affine Representation DoubleScalar.
From Ed25519Simd Require Import Wide51 PointResults.
From Ed25519Simd.CachedAdd Require CachedAddABI.
From Ed25519Simd.StageRound Require Audit ObjectBytes.
From Ed25519Simd.LadderStep Require Audit LinkedBytes Callees.
From Ed25519Simd.FullLadder Require Import LoopLayout LinkedBytes Operands Accumulator Audit.
From Ed25519Simd.FullLadder Require StageCall Frame.
Import ListNotations. Local Open Scope Z_scope.
Module SA := Ed25519Simd.StageRound.Audit.
Local Notation code:=Ed25519Simd.FullLadder.LinkedBytes.symbol_bytes.
Local Notation stage_bytes:=Ed25519Simd.StageRound.ObjectBytes.symbol_bytes.

Definition block off n : list instruction := match decode_block n [(0,code)] off with Some ops=>ops | None=>[] end.
Definition stage_args := Eval vm_compute in block round_entry 7.
Definition step_args := Eval vm_compute in block stage_return 5.
Definition flag_load := Eval vm_compute in block flag_offset 2.
Definition step_jump := Eval vm_compute in block step_call 1.
Definition count := Eval vm_compute in block step_return 2.
Lemma blocks : decode_block 7 [(0,code)] round_entry=Some stage_args /\ decode_block 5 [(0,code)] stage_return=Some step_args /\
 decode_block 2 [(0,code)] flag_offset=Some flag_load /\ decode_block 1 [(0,code)] step_call=Some step_jump /\
 decode_block 2 [(0,code)] step_return=Some count.
Proof. vm_compute;repeat split. Qed.
Lemma targets : entry_pc+stage_return-stage_distance=stage_pc /\ entry_pc+step_return-step_distance=L.wrapper_pc.
Proof. vm_compute;split;reflexivity. Qed.

Definition words c a:=ByteRanges.buffer_words (byte c) a.
Lemma words_load c a i : words c a i=load 8 c (a+8*Z.of_nat i).
Proof. reflexivity. Qed.

Lemma low_word s a : load 8 s a<2^32 -> load 4 s a=load 8 s a.
Proof.
 intro H;unfold load in *;change 8%nat with (4+4)%nat in *;rewrite Octets.read_le_split in *.
 pose proof (load_range 4 s a) as L;pose proof (load_range 4 s (a+Z.of_nat 4)) as U;unfold load in L,U.
 change (256^Z.of_nat 4) with (2^32) in *;change (2^(8*Z.of_nat 4)) with (2^32) in *;nia.
Qed.
Lemma chain perm pol k1 s u (post:state->Prop) : G.run perm pol k1 s=Some u ->
 (exists k t,G.run perm pol k u=Some t /\ post t) -> exists k t,G.run perm pol k s=Some t /\ post t.
Proof. intros R (k & t & R' & Q);exists (k1+k)%nat,t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ R R')|exact Q]. Qed.

Local Ltac fin := rewrite ?w64_small by lia;first [reflexivity|lia].
Local Ltac ev := sym_eval;first [reflexivity|assumption|lia|f_equal;lia].

Section Round.
Variables (slide:Z) (c0:state) (B:point) (A:nat->point) (full:bool).
Local Notation o:=(slide+entry_pc).
Local Notation top:=(reg c0 RSP).
Local Notation pt:=(reg c0 RDI).
Local Notation base:=(base_of c0).
Local Notation perm:=(permissions slide c0).
Local Notation pol:=(store_policy c0).
Hypotheses (P:placement slide c0) (Mode:reg c0 R9=bits full)
 (Fits:forall a n,In (a,n) (external_ranges c0) -> fits64 a n)
 (Digits:signed_digits c0) (Tables:valid_tables c0 B A)
 (stage:SA.native stage_bytes) (step:LA.ladder_contract).

Record head n c : Prop := {
 at_body : rip c=w64(o+round_entry);
 sp : reg c RSP=base; bp : reg c RBP=top-8; bx : reg c RBX=pt;
 keys : reg c R12=reg c0 RSI; affine_table : reg c R13=reg c0 RDX; scalar : reg c R14=reg c0 RCX;
 counter : reg c R15=Z.of_nat n+1;
 challenge : load 8 c (top-56)=reg c0 R8; mode : load 8 c (top-64)=reg c0 R9;
 texts_loaded : forall a bs,In (a,bs) texts -> loaded c (slide+a) bs;
 sources : forall a m x,In (a,m) (external_ranges c0) -> a<=x<a+m -> byte c x=byte c0 x;
 bound : strict (words c pt);
 value : seeded_xyz (words c pt) (accumulated c0 B A (32-S n))
}.

Definition round_post n c t:=
 rip t=w64(o+if Nat.eqb n 0 then loop_exit else round_entry) /\
 reg t RSP=base /\ reg t RBP=top-8 /\ reg t RBX=pt /\
 reg t R12=reg c0 RSI /\ reg t R13=reg c0 RDX /\ reg t R14=reg c0 RCX /\ reg t R15=Z.of_nat n /\
 (forall x,~(pt<=x<pt+1280) -> ~(base-1360<=x<base+3520) -> byte t x=byte c x) /\
 strict (words t pt) /\ extended (full && Nat.eqb n 0) (words t pt) (accumulated c0 B A (32-n)) /\
 ((full && Nat.eqb n 0)=false -> zero_t (words t pt)).

Theorem round n c : (n<31)%nat -> head n c -> exists k t,G.run perm pol k c=Some t /\ round_post n c t.
Proof.
 intros N H;destruct H as [PC SP BP BX R12' R13' R14' R15' Chal Flag Code Src Bound Value].
 pose proof (Frame.stack _ _ P) as Top;pose proof (Frame.pad _ _ P) as Pad;pose proof (Frame.base_value c0) as BV.
 pose proof (Frame.aligned _ _ P) as BA;pose proof (Frame.point _ _ P) as PT;pose proof (Frame.base_range _ _ P) as BR.
 pose proof (Frame.read_stack slide c0) as RS;pose proof (Frame.write_stack c0) as WS.
 pose proof (Frame.read_point slide c0) as RP;pose proof (Frame.write_point c0) as WP.
 assert (Own:In (entry_pc,code) texts) by (left;reflexivity).
 pose proof (Frame.text_fit _ _ P _ _ Own) as Fit;pose proof (Frame.text_ro _ _ P _ _ Own) as RO.
 assert (X:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true)
   by (intros j J;apply (Frame.text_exec slide c0 _ _ Own);lia).
 assert (Len:Z.of_nat(length code)=text_size) by reflexivity.
 pose proof (Code _ _ Own) as Map.
 symbolic_on Map Fit RO X (proj1 blocks).
 intros First M1.
 match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into e1 end.
 pose proof targets as [TS TW].
 assert (S1:reg e1 RSP=base-8) by (sym_eval;lia).
 assert (D1:reg e1 RDI=base) by (sym_eval;reflexivity).
 assert (I1:reg e1 RSI=reg c0 RSI) by (sym_eval;reflexivity).
 assert (X1:reg e1 RDX=reg c0 RDX) by (sym_eval;reflexivity).
 assert (C1:reg e1 RCX=reg c0 RCX) by (sym_eval;reflexivity).
 assert (A1:reg e1 R8=reg c0 R8) by (sym_eval;rewrite <-Chal;f_equal;lia).
 assert (N1:reg e1 R9=Z.of_nat n) by (sym_eval;fin).
 assert (K1:forall g,In g SysV.callee_saved -> reg e1 g=reg c g)
   by (intros g G;cbn [SysV.callee_saved In] in G;repeat destruct G as [<-|G];try contradiction;sym_eval;reflexivity).
 assert (P1:rip e1=w64(slide+stage_pc)) by (sym_eval;f_equal;lia).
 assert (L1:load 8 e1 (base-8)=o+stage_return) by (sym_eval;fin).
 assert (B1:forall x,~(base-8<=x<base) -> byte e1 x=byte c x) by (intros x Y;sym_eval;reflexivity).
 assert (T1:forall a bs,In (a,bs) texts -> loaded e1 (slide+a) bs)
   by (intros a bs I;exact (run_loaded _ _ _ _ _ _ _ First (Code _ _ I) (Frame.text_ro _ _ P _ _ I))).
 clear M1.
 assert (StageText:In (stage_pc,stage_bytes) texts) by (right;left;reflexivity).
 destruct (loaded_images _ _ P _ _ (Frame.text_image _ _ StageText)) as [SF [_ SD]].
 assert (Ext:forall a m,In (a,m) (external_ranges c0) -> 0<=a /\ a+m<=2^64 /\ (a+m<=base-8 \/ base+3520<=a)).
 { intros a m I;destruct (Fits _ _ I);destruct (source_regions _ _ P _ _ I) as [_ D];unfold ByteRanges.disjoint in D;lia. }
 destruct (StageCall.staged (slide+stage_pc) base c0 perm pol stage (Frame.text_fit _ _ P _ _ StageText)
   (Frame.text_exec slide c0 _ _ StageText) ltac:(lia) BA ltac:(unfold ByteRanges.disjoint in SD;lia) Ext
   (Frame.read_external slide c0) ltac:(intros x Y;apply RS;lia) ltac:(intros x Y;apply WS;lia) Digits
   n e1 ltac:(lia) S1 D1 I1 X1 C1 A1 N1
   ltac:(intros a m x I Y;rewrite B1 by (destruct (Ext a m I);lia);apply (Src a m x I Y))
   (T1 _ _ StageText) P1) as (k1 & t1 & Run1 & Back1 & SP1 & Saved1 & Out1 & Rows1).
 apply (chain _ _ _ _ _ _ Run1).
 assert (P2:rip t1=w64(o+stage_return)) by (rewrite Back1,L1;fin).
 assert (S2:reg t1 RSP=base) by exact SP1.
 assert (K2:forall g,In g SysV.callee_saved -> reg t1 g=reg c g) by (intros g G;rewrite Saved1,K1 by exact G;reflexivity).
 assert (BX2:reg t1 RBX=pt) by (rewrite K2 by (cbn;tauto);exact BX).
 assert (BP2:reg t1 RBP=top-8) by (rewrite K2 by (cbn;tauto);exact BP).
 assert (R15_2:reg t1 R15=Z.of_nat n+1) by (rewrite K2 by (cbn;tauto);exact R15').
 assert (B2:forall x,~(base-8<=x<base+3520) -> byte t1 x=byte c x) by (intros x Y;rewrite Out1,B1 by lia;reflexivity).
 assert (T2:forall a bs,In (a,bs) texts -> loaded t1 (slide+a) bs)
   by (intros a bs I;exact (run_loaded _ _ _ _ _ _ _ Run1 (T1 _ _ I) (Frame.text_ro _ _ P _ _ I))).
 assert (F2:load 4 t1 (top-64)=bits full).
 { rewrite low_word;[|rewrite <-(load_ext 8 c t1);[rewrite Flag,Mode;destruct full;cbn;lia|intros;rewrite B2;[reflexivity|lia]]].
   rewrite <-(load_ext 8 c t1);[rewrite Flag;exact Mode|intros;rewrite B2;[reflexivity|lia]]. }
 assert (W2:forall i,(i<160)%nat -> words t1 pt i=words c pt i)
   by (intros i I;rewrite !words_load;apply load_ext;intros k K;apply B2;destruct PT as (_ & _ & _ & PS);lia).
 pose proof (T2 _ _ Own) as M2;clear First Run1.
 assert (Entry:exists k e2,G.run perm pol k t1=Some e2 /\ rip e2=w64(slide+L.wrapper_pc) /\
   reg e2 RSP=base-8 /\ reg e2 RDI=pt /\ reg e2 RSI=base /\ reg e2 RDX=bits (full && Nat.eqb n 0) /\
   load 8 e2 (base-8)=o+step_return /\ (forall g,In g SysV.callee_saved -> reg e2 g=reg c g) /\
   (forall x,~(base-8<=x<base) -> byte e2 x=byte t1 x)).
 { destruct (Nat.eq_dec n 0) as [->|NZ].
   - symbolic_on M2 Fit RO X (proj1 (proj2 blocks));intros _ M3.
     symbolic_on M3 Fit RO X (proj1 (proj2 (proj2 blocks)));intros _ M4.
     match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => exists 0%nat,u end.
     split;[reflexivity|split;[ev|split;[ev|split;[ev|split;[ev|]]]]].
     split;[sym_eval;replace (top-8+-56) with (top-64) by ring;rewrite F2,Bool.andb_true_r;destruct full;reflexivity|].
     split;[sym_eval;fin|split].
     + intros g G;rewrite <-K2 by exact G;cbn [SysV.callee_saved In] in G;repeat destruct G as [<-|G];try contradiction;sym_eval;reflexivity.
     + intros x Y;sym_eval;reflexivity.
   - symbolic_on M2 Fit RO X (proj1 (proj2 blocks));intros _ M3.
     symbolic_on M3 Fit RO X (proj1 (proj2 (proj2 (proj2 blocks))));intros _ M4.
     match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => exists 0%nat,u end.
     split;[reflexivity|split;[ev|split;[ev|split;[ev|split;[ev|]]]]].
     split;[sym_eval;rewrite (proj2 (Nat.eqb_neq n 0) NZ),Bool.andb_false_r;reflexivity|].
     split;[sym_eval;fin|split].
     + intros g G;rewrite <-K2 by exact G;cbn [SysV.callee_saved In] in G;repeat destruct G as [<-|G];try contradiction;sym_eval;reflexivity.
     + intros x Y;sym_eval;reflexivity. }
 destruct Entry as (k2 & e2 & Run2 & P3 & S3 & D3 & I3 & X3 & L3 & K3 & B3).
 apply (chain _ _ _ _ _ _ Run2).
 assert (T3:forall a bs,In (a,bs) texts -> loaded e2 (slide+a) bs)
   by (intros a bs I;exact (run_loaded _ _ _ _ _ _ _ Run2 (T2 _ _ I) (Frame.text_ro _ _ P _ _ I))).
 clear Run2 M2.
 assert (Stage:forall k i j,(i<SA.columns k)%nat -> (j<8)%nat ->
   cell (words e2 (base+64*Z.of_nat(SA.first_row k))) i j=table_row c0 j (affine k) (weight c0 j n k) i).
 { intros k i j I J;unfold cell;rewrite words_load,<-(Rows1 k i j I J).
   rewrite <-(load_ext 8 t1 e2);[f_equal;rewrite Nat2Z.inj_add,Nat2Z.inj_add,Nat2Z.inj_mul;lia|].
   intros b Bb;rewrite B3;[reflexivity|destruct k;cbn [SA.first_row SA.columns] in *;lia]. }
 assert (Legal:forall k j,(j<8)%nat -> legal_index (affine k) (weight c0 j n k)) by (intros;apply legal_weight;auto;lia).
 assert (Ops:forall k,cache_bounds (affine k) (words e2 (base+64*Z.of_nat(SA.first_row k))) /\ forall j,(j<8)%nat ->
   represents_cache (cache_values (affine k) (words e2 (base+64*Z.of_nat(SA.first_row k))) j) (operand_point c0 B A j n k)).
 { intro k;apply (selected_words c0 B A n k _ Tables (Legal k));intros i j I J;apply Stage;[destruct k;exact I|exact J]. }
 destruct (Ops S.Odd) as [OB OR];destruct (Ops S.Base) as [BB BRp];destruct (Ops S.Even) as [EB ER].
 cbn [affine SA.first_row Z.of_nat Pos.of_succ_nat] in OB,OR,BB,BRp,EB,ER.
 rewrite Z.mul_0_r,Z.add_0_r in OB,OR.
 assert (W3:forall i,(i<160)%nat -> words e2 pt i=words c pt i).
 { intros i I;rewrite <-W2 by exact I;rewrite !words_load;apply load_ext;intros b Bb;apply B3.
   destruct PT as (_ & _ & _ & PS);lia. }
 assert (Loose:loose_xyz (words e2 pt)).
 { apply strict_loose;intros cc j Cc J i Ii;unfold cell;rewrite W3 by lia;apply Bound;assumption. }
 assert (Place:LA.placement_ok slide (base-1344) 16 (reg e2 RDI) (reg e2 RSI))
   by (rewrite D3,I3;exact (ladder_placement _ _ _ (child_layout _ _ P))).
 destruct (step slide (base-1344) 16 (full && Nat.eqb n 0) e2 Place
   ltac:(intros a bs I;apply T3;do 2 right;exact I) P3 ltac:(rewrite S3;lia) X3
   ltac:(rewrite D3;exact Loose) ltac:(rewrite I3;exact OB) ltac:(rewrite I3;exact BB) ltac:(rewrite I3;exact EB))
   as (k3 & t2 & Run3 & Ret3 & Strict3 & Val3 & Zero3 & Group3).
 rewrite D3,I3 in *.
 assert (Run3':G.run perm pol k3 e2=Some t2).
 { eapply Permissions.run_weaken;[| | |exact Run3].
   - intros x Wx;cbv [LA.store_policy RegionCore.buffers_policy writable] in Wx;
     rewrite orb_true_iff,!RegionCore.between_spec in Wx;destruct Wx as [Wx|Wx];[apply WP;lia|apply WS;lia].
   - intros x Ex;unfold permissions,texts,G.executable,BlockAccess.image_byte in *;rewrite existsb_app;
     apply orb_true_iff;right;exact Ex.
   - intros x Rx;apply existsb_exists in Rx as [[a m] [Member Inside]];apply Permissions.within_spec in Inside.
     destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;[apply RP;lia|apply RS;lia|apply RS;lia]. }
 apply (chain _ _ _ _ _ _ Run3').
 pose proof (run_outside _ _ _ _ _ Run3) as Out3.
 destruct Ret3 as (Link3 & Top3 & Saved3).
 assert (P4:rip t2=w64(o+step_return)) by (rewrite Link3,S3,L3;fin).
 assert (S4:reg t2 RSP=base) by (rewrite Top3,S3;fin).
 assert (K4:forall g,In g SysV.callee_saved -> reg t2 g=reg c g) by (intros g G;rewrite Saved3,K3 by (apply SysV.saved_number,G || exact G);reflexivity).
 assert (B4:forall x,~(pt<=x<pt+1280) -> ~(base-1360<=x<base+3520) -> byte t2 x=byte c x).
 { intros x Y Z;rewrite Out3,B3,B2 by (lia || (cbv [LA.store_policy RegionCore.buffers_policy writable];
     apply orb_false_iff;rewrite <-!Bool.not_true_iff_false,!RegionCore.between_spec;lia));reflexivity. }
 assert (M5:loaded t2 o code) by exact (run_loaded _ _ _ _ _ _ _ Run3' (T3 _ _ Own) (Frame.text_ro _ _ P _ _ Own)).
 assert (R15_4:reg t2 R15=Z.of_nat n+1) by (rewrite K4 by (cbn;tauto);exact R15').
 assert (Count:exists t,G.run perm pol 2 t2=Some t /\ rip t=w64(o+if Nat.eqb n 0 then loop_exit else round_entry) /\
   reg t R15=Z.of_nat n /\ (forall g,g<>R15 -> reg t g=reg t2 g) /\ (forall x,byte t x=byte t2 x)).
 { destruct (Nat.eq_dec n 0) as [->|NZ];symbolic M5 Fit RO X (proj2 (proj2 (proj2 (proj2 blocks)))).
   all: try (intros g G;sym_eval;reflexivity).
   all: try (intros x;sym_eval;reflexivity).
   all: first [rewrite (proj2 (Nat.eqb_neq n 0) NZ)|cbn [Nat.eqb]];fin. }
 destruct Count as (t & Run4 & P5 & R15_5 & K5 & B5).
 exists 2%nat,t;split;[exact Run4|].
 unfold round_post;split;[exact P5|].
 split;[rewrite K5,S4 by discriminate;reflexivity|].
 split;[rewrite K5,K4 by (discriminate || cbn;tauto);exact BP|].
 split;[rewrite K5,K4 by (discriminate || cbn;tauto);exact BX|].
 split;[rewrite K5,K4 by (discriminate || cbn;tauto);exact R12'|].
 split;[rewrite K5,K4 by (discriminate || cbn;tauto);exact R13'|].
 split;[rewrite K5,K4 by (discriminate || cbn;tauto);exact R14'|].
 split;[exact R15_5|].
 assert (W5:forall i,words t pt i=words t2 pt i) by (intros i;rewrite !words_load;apply load_ext;intros;apply B5).
 split;[intros x Y Z;rewrite B5;apply B4;assumption|].
 split;[intros cc j Cc J i Ii;unfold cell;rewrite W5;apply Strict3;assumption|].
 split.
 - intros j J;rewrite (point_values_ext _ _ _ (fun i _=>W5 i) J).
   assert (Hx:represents_xyz (point_values (words e2 pt) j) (accumulated c0 B A (32-S n) j))
     by (rewrite (point_values_ext _ _ _ W3 J);apply Value,J).
   pose proof (Group3 j (accumulated c0 B A (32-S n) j) (operand_point c0 B A j n S.Odd)
     (operand_point c0 B A j n S.Base) (operand_point c0 B A j n S.Even) J Hx (OR j J) (BRp j J) (ER j J)) as R.
   unfold operand_point,weight,affine in R;cbn iota in R;unfold accumulated in R |- *.
   rewrite digit_ladder_round in R by lia;exact R.
 - intros F i j I J;unfold cell;rewrite W5;apply Zero3;assumption.
Qed.
End Round.
