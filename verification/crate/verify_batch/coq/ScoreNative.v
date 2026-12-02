(* The ZIP-215 scorer from its entry through the scatter RET, composed on
   the core machine: the candidate wrapper, the torsion check and scatter,
   with the verdict each output byte carries for the original descriptor. *)
From Coq Require Import List ZArith Bool Lia.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage Audit.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program Symbolic.
From Machine.core.theory Require Permissions ByteRanges BlockAccess SysV ImageMemory.
From Curve25519 Require Import Scalar SignedRadix16.
From Curve25519.group Require Import Affine Representation SignedMultiple DoubleScalar.
From ProofArithmetic Require Import Radix.
From Ed25519Simd Require Import Wide51.
From Machine Require sym.regions.RegionAccess sym.WalkSound.

From Ed25519Simd.Zip215 Require DecodedBytes CandidateBytes ScatterBytes.
From Ed25519Simd.Decode Require HelperBytes.
From Ed25519Simd.PrepareChunk Require Caller.
From Ed25519Simd.Torsion Require Audit Object ObjectBytes.
From Ed25519Simd.Radix16 Require Audit Object LinkedBytes.
From Ed25519Simd.FullLadder Require Audit Operands LinkedBytes.
From Ed25519Simd.Scalar Require ObjectBytes ScalarSpec.
From Ed25519Simd.VerifyBatch Require WindowFacts ScorerNative CandidateNative ScatterNative.
From Ed25519Simd.VerifyBatch Require ScoreAccess CandidateAccess ScoreSetup ScorePublishCore ScoredChunk.
From Ed25519Simd.VerifyBatch Require HashLayout RootDecision BatchDecode DecodedRows LadderTables ReducedDigest ScalarReject Tables TableCertificate.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Module D:=Ed25519Simd.Radix16.Audit.

Lemma torsion_bytes : Torsion.ObjectBytes.symbol_bytes=Decode.HelperBytes.symbol_bytes.
Proof. vm_compute;reflexivity. Qed.

Section Score.
Context {window:BatchWindow.t}.
Variables (bias pc:Z) (text:list Z) (e:State.state).
Hypotheses (adm:caller_conditions Equations.Zip215 bias pc text e) (remaining:(0<BatchWindow.remaining e)%nat).
Local Notation f:=(Rows.frame e).
Local Notation buf:=(ScorerNative.buffer (Rows.frame e-8)).
Local Notation policy:=(store_policy e).
Local Notation perm:=(ScoreAccess.permissions bias e).
Local Notation eligible:=(HashLayout.eligible Equations.Zip215 e).

Let live : (0<Scatter.count e)%nat.
Proof. pose proof (BatchWindow.total e remaining);lia. Qed.

(* The key-table pointers the candidate passes: the window's own table or
   the identity table. *)
Definition key_pointers c:=forall j,(j<8)%nat -> let p:=load 8 c (f+768+8*Z.of_nat j) in
 p=reg e R8 \/ p=scratch e+PrepareChunk.Caller.table_offset j.

(* The ladder's core contract at the candidate's call site, under the
   scorer's permissions. *)
Hypothesis ladder:forall c,rip c=w64(bias+FullLadder.LinkedBytes.entry_pc) ->
 (forall a bs,In (a,bs) FullLadder.Audit.texts -> loaded c (bias+a) bs) -> reg c RSP=buf-552 -> reg c RDI=buf ->
 reg c RSI=f+768 -> reg c RDX=reg e R9 -> reg c RCX=scratch e+512 -> reg c R8=buf-544 -> reg c R9=1 ->
 (forall j k,(j<8)%nat -> (k<64)%nat -> -8<=signed_byte (byte c (scratch e+512+64*Z.of_nat j+Z.of_nat k))<8 /\
    -8<=signed_byte (byte c (buf-544+64*Z.of_nat j+Z.of_nat k))<8) ->
 CandidateNative.ladder_tables c (f+768) (reg e R9) Equations.generator (LadderTables.key e) /\ key_pointers c ->
 exists n t,G.run perm policy n c=Some t /\
 rip t=load 8 c (buf-552) /\ reg t RSP=buf-544 /\ (forall g,In g SysV.callee_saved -> reg t g=reg c g) /\
 (forall x,~(buf<=x<buf+1280) -> ~(buf-552-5032<=x<buf-552) -> byte t x=byte c x) /\
 strict (ByteRanges.buffer_words (byte t) buf) /\
 forall j,(j<8)%nat -> represents_point true (point_values (ByteRanges.buffer_words (byte t) buf) j)
   (combination (number 16 (D.signed_digits (byte c) (scratch e+512) j)) (number 16 (D.signed_digits (byte c) (buf-544) j))
     Equations.generator (LadderTables.key e j)).

(* The scorer's entry state, set up by the batch wrapper after SHA. *)
Record entered (c:state) : Prop := Entered {
 at_scorer : rip c=w64(bias+Zip215.DecodedBytes.address);
 stack : reg c RSP=f-8;
 link : load 8 c (f-8)=bias+pc+539;
 record : reg c RDI=f+768;
 r_rows : reg c RSI=BatchDecode.point e true;
 valid_byte : 0<=reg c RDX<256;
 valid : forall j,(j<8)%nat -> (Z.testbit (reg c RDX) (Z.of_nat j)=true <-> RootDecision.decodes true e j);
 meta_ptr : reg c RCX=f+856;
 out_ptr : reg c R8=output e;
 out_len : reg c R9=Z.of_nat (Scatter.count e);
 base_ptr : load 8 c (f+832)=reg e R9;
 digit_ptr : load 8 c (f+840)=scratch e+512;
 digest_ptr : load 8 c (f+848)=f;
 table_ptrs : forall j,(j<8)%nat -> let p:=load 8 c (f+768+8*Z.of_nat j) in
   (RootDecision.decodes false e j -> p=scratch e+PrepareChunk.Caller.table_offset j) /\
   (~RootDecision.decodes false e j -> p=reg e R8);
 flags : forall j,(j<8)%nat -> let b:=byte c (f+856+Z.of_nat j) in (b=0 \/ b=1) /\ (b=1 <-> eligible j);
 metadata : BatchWindow.metadata e (byte c);
 digest : forall j,(j<8)%nat -> eligible j ->
   ScalarSpec.lane_input (ByteRanges.buffer_words (byte c) f) j=
   little_endian (SHA512.Spec.sha512 (r_bytes(HashLayout.row e j)++key_bytes(HashLayout.row e j)++message(HashLayout.row e j)));
 s_digits : forall j,(j<8)%nat -> let x:=ScalarReject.original_scalar e (BatchWindow.row e j) in
   let ds:=D.signed_digits (byte c) (scratch e+512) j in
   if x <? L then Forall (fun d=> -8<=d<8) ds /\ number 16 ds=x else ds=repeat 0 64;
 key_tables : forall j d,(j<8)%nat -> -8<=d<=8 ->
   let v:=fun i=>load 8 c (scratch e+PrepareChunk.Caller.table_offset j+160*(8+d)+8*Z.of_nat i) in
   (forall i,(i<20)%nat -> 0<=v i<2^52) /\
   forall P,PointEncoding.decodes (BatchDecode.original_encoding false e j) P -> represents_cache (scalar_cache false v) (scale d P);
 r_points : DecodedRows.geometry true e (ByteRanges.buffer_words (byte c) (BatchDecode.point e true));
 kept : WindowFacts.original e c
}.


Lemma scorer_image : In (Zip215.DecodedBytes.address,Zip215.DecodedBytes.symbol_bytes) (children Equations.Zip215).
Proof. exact (ScoreSetup.image Equations.Zip215). Qed.
Lemma candidate_image : In (Zip215.CandidateBytes.address,Zip215.CandidateBytes.symbol_bytes) (children Equations.Zip215).
Proof. apply in_or_app;right;right;left;reflexivity. Qed.
Lemma helper_image : In (Decode.HelperBytes.address,Decode.HelperBytes.symbol_bytes) (children Equations.Zip215).
Proof. apply in_or_app;left;do 7 right;left;reflexivity. Qed.
Lemma scatter_image : In (Zip215.ScatterBytes.address,Zip215.ScatterBytes.symbol_bytes) (children Equations.Zip215).
Proof. exact (LoadedImage.scatter Equations.Zip215). Qed.

Lemma fetch_text a bs : In (a,bs) ScoreAccess.texts -> forall j,(j<length bs)%nat -> G.executable perm (bias+a+Z.of_nat j)=true.
Proof. intros M j J;eapply BlockAccess.image_member;[exact M|lia]. Qed.
Lemma read_stack x : sp e-16384<=x<sp e -> G.readable perm x=true.
Proof. intro X;cbn [ScoreAccess.permissions G.readable];apply orb_true_iff;right;eapply RegionAccess.byte_region;[left;reflexivity|lia]. Qed.
Lemma read_scratch x : scratch e<=x<scratch e+25344 -> G.readable perm x=true.
Proof. intro X;cbn [ScoreAccess.permissions G.readable];apply orb_true_iff;right;eapply RegionAccess.byte_region;[right;left;reflexivity|lia]. Qed.
Lemma write_stack x : sp e-16384<=x<sp e -> State.writable policy x=true.
Proof. intro X;apply store_policy_spec;left;unfold span;lia. Qed.

Lemma ladder_texts a bs : In (a,bs) FullLadder.Audit.texts -> In (a,bs) (children Equations.Zip215).
Proof.
 intro Member;apply in_or_app;left;do 11 right.
 destruct Member as [E|[E|[E|[E|[E|[]]]]]];injection E as <- <-;repeat first [left;reflexivity|right].
Qed.
Lemma wrapper_image : In (Radix16.LinkedBytes.wrapper_pc,Radix16.LinkedBytes.symbol_bytes) (children Equations.Zip215).
Proof. apply in_or_app;left;do 9 right;left;reflexivity. Qed.
Lemma reducer_image : In (Radix16.LinkedBytes.reducer_pc,Scalar.ObjectBytes.symbol_bytes) (children Equations.Zip215).
Proof. apply in_or_app;left;do 10 right;left;reflexivity. Qed.
Lemma candidate_fetch x : G.executable (CandidateAccess.permissions Equations.Zip215 bias e) x=true -> G.executable perm x=true.
Proof.
 intro F;change (BlockAccess.image_byte bias ScoreAccess.texts x=true);unfold ScoreAccess.texts,BlockAccess.image_byte.
 rewrite existsb_app;apply orb_true_iff;right;exact F.
Qed.
Lemma candidate_read x : G.readable (CandidateAccess.permissions Equations.Zip215 bias e) x=true -> G.readable perm x=true.
Proof. intro R;cbn [ScoreAccess.permissions G.readable];apply orb_true_iff;right;exact R. Qed.

(* The ladder's table rows on any state that agrees with an entry state
   outside the scorer's stack frames. *)
Lemma tables_from c s : entered c -> (forall x,~(sp e-16384<=x<f+768) -> byte s x=byte c x) ->
 CandidateNative.ladder_tables s (f+768) (reg e R9) Equations.generator (LadderTables.key e) /\ key_pointers s.
Proof.
 intros En Same;split;[|intros j J;cbv zeta;
   assert (P:load 8 s (f+768+8*Z.of_nat j)=load 8 c (f+768+8*Z.of_nat j))
     by (apply load_ext;intros k K;cbn in K;apply Same;unfold Rows.frame,sp in *;lia);
   rewrite P;destruct (table_ptrs _ En j J) as [Local Fallback];
   destruct (LadderTables.choice (BatchDecode.original_encoding false e j)) as [Dec|[Bad _]];
   [right;apply Local,(proj2 (RootDecision.signed_encoding false e j));eexists;exact Dec|
    left;apply Fallback;intro DJ;destruct (proj1 (RootDecision.signed_encoding false e j) DJ) as [a A];exact (Bad a A)]].
destruct (batch_inputs _ _ _ _ _ adm live) as [Place [_ [_ [Maps _]]]].
 pose proof (callee_image _ _ _ _ _ adm live) as Image.
 pose proof (Tables.loaded _ _ TableCertificate.static_tables_correct Maps) as [BaseT IdT].
 destruct Maps as [[Bptr _] [Iptr _]].
 assert (Static:forall a n,In (a,n) LoadedImage.static_tables -> forall x,bias+a<=x<bias+a+n -> byte s x=byte e x).
 { intros a n M x X;assert (W:~Return.writable e x) by (apply (immutable _ _ _ _ Image);right;exists a,n;split;[exact M|exact X]).
   rewrite Same;[apply (kept _ En),W|intro Y;apply W;left;unfold span,Rows.frame,sp in *;lia]. }
 destruct (stack_ok _ Place) as [[SL SH] _];destruct (scratch_ok _ Place) as [[DL DH] _];pose proof (scratch_stack _ Place) as Apart.
 intros j aff d J D;unfold CandidateNative.table_row;destruct aff.
 - specialize (BaseT d D);cbv zeta in BaseT|-*.
   assert (Read:forall i,(i<15)%nat -> load 8 s (reg e R9+120*(136+d)+8*Z.of_nat i)=
     ByteRanges.read_word (byte e) (reg e R9+120*(136+d)+8*Z.of_nat i)).
   { intros i I;apply Basics.read_le_ext;intros k K;apply (Static _ _ (or_introl eq_refl));
     unfold FullLadder.Operands.legal_index in D;rewrite Bptr;lia. }
   split;[intros i I;rewrite Read by exact I;apply BaseT,I|].
   erewrite Wide51.scalar_cache_ext;[exact (proj2 BaseT)|exact Read].
 - assert (P:load 8 s (f+768+8*Z.of_nat j)=load 8 c (f+768+8*Z.of_nat j))
     by (apply load_ext;intros k K;cbn in K;apply Same;unfold Rows.frame,sp in *;lia).
   rewrite P;destruct (table_ptrs _ En j J) as [Local Fallback].
   destruct (LadderTables.choice (BatchDecode.original_encoding false e j)) as [Dec|[Bad Id]].
   + assert (DJ:RootDecision.decodes false e j) by (apply (proj2 (RootDecision.signed_encoding false e j));eexists;exact Dec).
     rewrite (Local DJ);destruct (key_tables _ En j d J D) as [B R];cbv zeta in B,R.
     assert (Read:forall i,(i<20)%nat -> load 8 s (scratch e+PrepareChunk.Caller.table_offset j+160*(8+d)+8*Z.of_nat i)=
       load 8 c (scratch e+PrepareChunk.Caller.table_offset j+160*(8+d)+8*Z.of_nat i)).
     { intros i I;apply load_ext;intros k K;cbn in K;apply Same.
       unfold FullLadder.Operands.legal_index,PrepareChunk.Caller.table_offset,PrepareChunk.Caller.tables_offset,PrepareChunk.Caller.table_stride,
         ByteRanges.disjoint,Rows.frame,sp in *;lia. }
     split;[intros i I;rewrite Read by exact I;apply B,I|].
     erewrite Wide51.scalar_cache_ext;[apply R;exact Dec|exact Read].
   + assert (NJ:~RootDecision.decodes false e j)
       by (intro DJ;destruct (proj1 (RootDecision.signed_encoding false e j) DJ) as [a A];exact (Bad a A)).
     rewrite (Fallback NJ);unfold LadderTables.key;rewrite Id.
     specialize (IdT d D);cbv zeta in IdT.
     assert (Read:forall i,(i<20)%nat -> load 8 s (reg e R8+160*(8+d)+8*Z.of_nat i)=
       ByteRanges.read_word (byte e) (reg e R8+160*(8+d)+8*Z.of_nat i)).
     { intros i I;apply Basics.read_le_ext;intros k K;apply (Static _ _ (or_intror (or_introl eq_refl)));
       unfold FullLadder.Operands.legal_index in D;rewrite Iptr;lia. }
     split;[intros i I;rewrite Read by exact I;apply IdT,I|].
     erewrite Wide51.scalar_cache_ext;[exact (proj2 IdT)|exact Read].
Qed.

(* A lane's output byte: its eligibility flag ANDed with its mask bit. *)
Lemma lane_value flag m j : (flag=0 \/ flag=1) -> 0<=m ->
 Z.land flag (m/2^Z.of_nat j) mod 256=Z.b2z ((flag=?1) && Z.testbit m (Z.of_nat j)).
Proof.
 intros [->| ->] M;[rewrite Z.land_0_l;reflexivity|cbn [Z.eqb andb Pos.eqb]].
 rewrite Z.land_comm;change 1 with (Z.ones 1);rewrite Z.land_ones by lia;change (2^1) with 2.
 rewrite (Z.testbit_spec' m (Z.of_nat j)) by lia;destruct (Z.mod_pos_bound (m/2^Z.of_nat j) 2 ltac:(lia)) as [A B].
 destruct (m/2^Z.of_nat j mod 2) as [|[]|];try lia;reflexivity.
Qed.

Theorem scored c : entered c -> exists n t m u,
 G.run perm policy n c=Some t /\ G.run (ScorePublishCore.scatter_permissions bias e) policy m t=Some u /\
 rip u=bias+pc+539 /\ reg u RSP=f /\ reg u RAX=1 /\ (forall g,In g SysV.callee_saved -> reg u g=reg c g) /\
 ScoredChunk.outputs Equations.Zip215 e (byte u) /\
 (forall x,~(sp e-16384<=x<f) ->
   (forall j,(j<BatchWindow.active e)%nat -> x<>output e+Z.of_nat(Scatter.position e (BatchWindow.first+j))) -> byte u x=byte c x) /\
 WindowFacts.original e u.
Proof.
 intro En;pose proof En as [IP SP Link DI SI VB Valid CX R8' R9' Base Sdig Dig Ptrs Flags Meta Digest Sdigits Tables Rrows Keep].
 destruct (batch_inputs _ _ _ _ _ adm live) as [Place [Borrow [_ [Maps [Idx Hash]]]]].
 pose proof (callee_image _ _ _ _ _ adm live) as Image.
 destruct (stack_ok _ Place) as [[SL SH] SA];destruct (scratch_ok _ Place) as [[DL DH] DA].
 pose proof (scratch_stack _ Place) as Apart.
 pose proof (Z.mod_pos_bound (f-8-48) 64 ltac:(lia)) as Pad.
 assert (Buf:buf=f-8-48-(f-8-48) mod 64-1280) by reflexivity.
 assert (BufA:buf mod 64=0) by (rewrite Buf;replace (f-8-48-(f-8-48) mod 64-1280) with (((f-8-48)/64-20)*64) by
   (pose proof (Z.div_mod (f-8-48) 64 ltac:(lia));lia);apply Z.mod_mul;lia).
 destruct (ScorerNative.entered perm policy bias (f-8)
   (WindowFacts.child_fit _ _ _ _ _ Image scorer_image) (WindowFacts.child_ro _ _ _ _ _ Image scorer_image)
   (fetch_text _ _ ltac:(left;reflexivity))
   ltac:(unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply read_stack;unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply write_stack;unfold ScorerNative.buffer,Rows.frame,sp in *;lia)
   ltac:(pose proof (WindowFacts.child_fit _ _ _ _ _ Image candidate_image);pose proof (WindowFacts.child_fit _ _ _ _ _ Image helper_image);
     pose proof (WindowFacts.child_fit _ _ _ _ _ Image scatter_image);
     assert (0<Z.of_nat(length Zip215.CandidateBytes.symbol_bytes)) by (vm_compute;reflexivity);
     assert (0<Z.of_nat(length Decode.HelperBytes.symbol_bytes)) by (vm_compute;reflexivity);
     assert (0<Z.of_nat(length Zip215.ScatterBytes.symbol_bytes)) by (vm_compute;reflexivity);lia)
   c (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep scorer_image) IP SP)
   as (t1 & Run1 & IP1 & SP1 & Link1 & DI1 & SI1 & BP1 & BX1 & R121 & R131 & R141 & R151 & S8 & S16 & S24 & S32 & S40 & S48 & Bytes1).
 pose proof (WindowFacts.original_after _ _ _ _ _ Keep Run1) as Keep1.
 assert (Dst:ReducedDigest.dst e=buf-544) by reflexivity.
 assert (TopT:f-8-48-(f-8-48) mod 64-1280=buf) by reflexivity.
 assert (Same1:forall x,~(buf-8<=x<f-8) -> byte t1 x=byte c x).
 { intros x X;apply Bytes1;lia. }
 assert (L1:forall a,f-8<=a -> load 8 t1 a=load 8 c a) by (intros a A;apply load_ext;intros k K;cbn in K;apply Same1;lia).
 pose proof (WindowFacts.child_fit _ _ _ _ _ Image wrapper_image) as WF.
 pose proof (WindowFacts.child_fit _ _ _ _ _ Image (ladder_texts _ _ (or_introl eq_refl))) as LF.
 assert (0<Z.of_nat(length Radix16.LinkedBytes.symbol_bytes)) by (vm_compute;reflexivity).
 assert (0<Z.of_nat(length FullLadder.LinkedBytes.symbol_bytes)) by (vm_compute;reflexivity).
 destruct (CandidateNative.candidate perm policy bias buf (f+768) (scratch e+512) (reg e R9) f
   Equations.generator (LadderTables.key e)
   (fun s=>CandidateNative.ladder_tables s (f+768) (reg e R9) Equations.generator (LadderTables.key e) /\ key_pointers s)
   (WindowFacts.child_fit _ _ _ _ _ Image candidate_image) (WindowFacts.child_ro _ _ _ _ _ Image candidate_image)
   (fetch_text _ _ ltac:(right;right;left;reflexivity))
   ltac:(unfold Rows.frame,sp in *;lia) BufA ltac:(unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply read_stack;unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply write_stack;unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply read_stack;unfold Rows.frame,sp in *;lia)
   ltac:(lia)
   ltac:(intros s x X;apply candidate_fetch,(CandidateAccess.digest_fetch Equations.Zip215 bias s e x X))
   ltac:(intros s x S1 S2 S3 X;apply candidate_read;
      exact (CandidateAccess.digest_read Equations.Zip215 bias e s Place ltac:(rewrite Dst;exact S1) ltac:(rewrite Dst;exact S2) S3 _ _ _ _ x X))
   ltac:(intros x X;apply write_stack;unfold Rows.frame,sp in *;lia)
   ltac:(pose proof (ReducedDigest.layout Equations.Zip215 bias e (LoadedImage.Environment Place Image)) as Lay;rewrite Dst in Lay;exact Lay)
   (WindowFacts.child_ro _ _ _ _ _ Image wrapper_image) (WindowFacts.child_ro _ _ _ _ _ Image reducer_image)
   ltac:(intros a bs M;exact (WindowFacts.child_ro _ _ _ _ _ Image (ladder_texts _ _ M)))
   ladder t1
   (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep1 candidate_image)
   ltac:(rewrite IP1;symmetry;apply w64_small;pose proof (WindowFacts.child_fit _ _ _ _ _ Image candidate_image);
     assert (0<Z.of_nat(length Zip215.CandidateBytes.symbol_bytes)) by (vm_compute;reflexivity);lia)
   SP1 DI1 ltac:(rewrite SI1;exact DI)
   (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep1 wrapper_image) (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep1 reducer_image)
   ltac:(intros a bs M;exact (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep1 (ladder_texts _ _ M)))
   ltac:(rewrite L1 by lia;replace (f+768+64) with (f+832) by ring;exact Base)
   ltac:(rewrite L1 by lia;replace (f+768+72) with (f+840) by ring;exact Sdig)
   ltac:(rewrite L1 by lia;replace (f+768+80) with (f+848) by ring;exact Dig)
   ltac:(unfold Rows.frame,sp in *;lia))
   as (n2 & t2 & Run2 & IP2 & SP2 & Saved2 & Bytes2 & Strict2 & Value2).
 { intros j k J K;rewrite Same1 by (destruct Apart;unfold Rows.frame,sp in *;lia).
   pose proof (Sdigits j J) as S;cbv zeta in S.
   assert (M:In (signed_byte (byte c (scratch e+512+64*Z.of_nat j+Z.of_nat k))) (D.signed_digits (byte c) (scratch e+512) j))
     by (unfold D.signed_digits;apply in_map_iff;exists k;split;[reflexivity|apply in_seq;lia]).
   destruct (_ <? L) in S;[destruct S as [Bounds _];rewrite Forall_forall in Bounds;apply Bounds,M|].
   rewrite S in M;apply repeat_spec in M;lia. }
 { destruct Apart;unfold Rows.frame,sp in *;lia. }
 { intros s S;apply (tables_from c s En);intros x X;rewrite S by (unfold ScorerNative.buffer,Rows.frame,sp in *;lia);apply Same1;unfold ScorerNative.buffer,Rows.frame,sp in *;lia. }
 pose proof (WindowFacts.original_after _ _ _ _ _ Keep1 Run2) as Keep2.
 pose proof (WindowFacts.child_fit _ _ _ _ _ Image scorer_image) as SF.
 assert (Len:Z.of_nat(length Zip215.DecodedBytes.symbol_bytes)=93) by reflexivity.
 assert (IP2':rip t2=w64(bias+Zip215.DecodedBytes.address+51)) by (rewrite IP2,Link1;symmetry;apply w64_small;lia).
 destruct (ScorerNative.torsion_call perm policy bias (f-8)
   (WindowFacts.child_fit _ _ _ _ _ Image scorer_image) (WindowFacts.child_ro _ _ _ _ _ Image scorer_image)
   (fetch_text _ _ ltac:(left;reflexivity))
   ltac:(unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply read_stack;unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply write_stack;unfold ScorerNative.buffer,Rows.frame,sp in *;lia)
   ltac:(pose proof (WindowFacts.child_fit _ _ _ _ _ Image candidate_image);pose proof (WindowFacts.child_fit _ _ _ _ _ Image helper_image);
     pose proof (WindowFacts.child_fit _ _ _ _ _ Image scatter_image);
     assert (0<Z.of_nat(length Zip215.CandidateBytes.symbol_bytes)) by (vm_compute;reflexivity);
     assert (0<Z.of_nat(length Decode.HelperBytes.symbol_bytes)) by (vm_compute;reflexivity);
     assert (0<Z.of_nat(length Zip215.ScatterBytes.symbol_bytes)) by (vm_compute;reflexivity);lia)
   t2 (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep2 scorer_image) IP2' SP2)
   as (t3 & Run3 & IP3 & SP3 & Link3 & DI3 & SI3 & Regs3 & Bytes3).
 rewrite (Saved2 RBX ltac:(cbn;tauto)),BX1,SI in SI3.
 pose proof (WindowFacts.original_after _ _ _ _ _ Keep2 Run3) as Keep3.
 assert (C3:forall x,~(buf-5600<=x<f-8) -> byte t3 x=byte c x).
 { intros x X;rewrite Bytes3 by lia;rewrite Bytes2 by lia;apply Same1;lia. }
 pose proof (WindowFacts.child_fit _ _ _ _ _ Image helper_image) as HF.
 pose proof (WindowFacts.child_fixed _ _ _ _ _ Image helper_image) as HX.
 assert (HL:0<Z.of_nat(length Decode.HelperBytes.symbol_bytes)) by (vm_compute;reflexivity).
 assert (Pt:BatchDecode.point e true=scratch e+2304) by reflexivity.
 assert (Placed:WalkSound.placed t3 (bias+Decode.HelperBytes.address) [(0,Torsion.ObjectBytes.symbol_bytes)] (fun _=>20%nat) 3 1032 0).
 { rewrite torsion_bytes;constructor.
   - lia.
   - rewrite IP3,Z.add_0_r;symmetry;apply w64_small;lia.
   - unfold WalkSound.top,WalkSound.entry;rewrite SP3.
     replace (buf-8) with (56+(buf/64-1)*64) by (pose proof (Z.div_mod buf 64 ltac:(lia));lia);rewrite Z.mod_add by lia;reflexivity.
   - unfold WalkSound.top;rewrite SP3;unfold Rows.frame,sp in *;lia.
   - intros a bs [E|[]];injection E as <- <-;rewrite Z.add_0_r;split;[|lia].
     exact (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep3 helper_image).
   - intros a bs [E|[]] k K;injection E as <- <-;unfold WalkSound.writable_window,WalkSound.top;rewrite SP3.
     apply Bool.not_true_is_false;rewrite andb_true_iff,Z.leb_le,Z.ltb_lt;intros [A B].
     apply (HX (bias+Decode.HelperBytes.address+0+Z.of_nat k));[lia|left;unfold span,Rows.frame,sp in *;lia].
   - intros b [->| ->];cbn [Z.of_nat Pos.of_succ_nat];unfold WalkSound.writable_window,WalkSound.top;rewrite SP3;
       [rewrite SI3,Pt|rewrite DI3];(split;[unfold Rows.frame,sp in *;lia|]);intros x X;
       apply Bool.not_true_is_false;rewrite andb_true_iff,Z.leb_le,Z.ltb_lt;intros [A B];
       destruct Apart;unfold ByteRanges.disjoint,Rows.frame,sp in *;lia. }
 assert (RowsP:forall k,(k<160)%nat -> Torsion.Audit.core_rows t3 RDI k=ByteRanges.buffer_words (byte t2) buf k).
 { intros k K;unfold Torsion.Audit.core_rows,ByteRanges.buffer_words,ByteRanges.read_word;rewrite DI3.
   apply Basics.read_le_ext;intros i I;apply Bytes3;lia. }
 assert (RowsR:forall k,(k<160)%nat -> Torsion.Audit.core_rows t3 RSI k=ByteRanges.buffer_words (byte c) (BatchDecode.point e true) k).
 { intros k K;unfold Torsion.Audit.core_rows,ByteRanges.buffer_words,ByteRanges.read_word;rewrite SI3.
   apply Basics.read_le_ext;intros i I;apply C3;rewrite Pt;destruct Apart;unfold ByteRanges.disjoint,Rows.frame,sp in *;lia. }
 assert (Inputs:Torsion.Audit.input_bounds (Torsion.Audit.core_rows t3 RDI) (Torsion.Audit.core_rows t3 RSI)).
 { intros i j I J;unfold cell;rewrite RowsP,RowsR by lia;split.
   - exact (strict_split _ Strict2 i j I J).
   - intros _;exact (proj1 Rrows i j I J). }
 destruct (Torsion.Audit.core_return _ Torsion.Object.assembled_torsion_correct t3 (bias+Decode.HelperBytes.address) 3 Placed Inputs)
   as (k4 & t4 & mask & Run4 & Ret4 & MaskB & Lanes).
 assert (Run4':G.run perm policy k4 t3=Some t4).
 { eapply Permissions.run_weaken;[| | |exact Run4].
   - intros x X;cbv [WalkSound.pol State.writable] in X;unfold WalkSound.writable_window,WalkSound.top in X;rewrite SP3 in X.
     apply andb_true_iff in X as [A B];apply Z.leb_le in A;apply Z.ltb_lt in B;apply write_stack;unfold Rows.frame,sp in *;lia.
   - intros x X;cbv [WalkSound.permissions G.executable] in X;apply existsb_exists in X as ([a bs] & [E|[]] & X).
     injection E as <- <-;apply ImageMemory.inside in X;rewrite torsion_bytes in X.
     eapply BlockAccess.image_member;[right;left;reflexivity|lia].
   - intros x X;cbv [WalkSound.permissions G.readable WalkSound.readable] in X;rewrite !orb_true_iff in X.
     cbn [ScoreAccess.permissions G.readable];apply orb_true_iff.
     destruct X as [[[Lit|Stk]|R]|P].
     + left;apply existsb_exists in Lit as ([a bs] & [E|[]] & X);injection E as <- <-;apply ImageMemory.inside in X.
       rewrite torsion_bytes in X;apply Permissions.within_spec;lia.
     + right;apply Permissions.within_spec in Stk;unfold WalkSound.top in Stk;rewrite SP3 in Stk.
       eapply RegionAccess.byte_region;[left;reflexivity|unfold Rows.frame,sp in *;lia].
     + right;apply Permissions.within_spec in R;rewrite SI3,Pt in R;cbn in R.
       eapply RegionAccess.byte_region;[right;left;reflexivity|lia].
     + right;apply Permissions.within_spec in P;rewrite DI3 in P;cbn in P.
       eapply RegionAccess.byte_region;[left;reflexivity|unfold Rows.frame,sp in *;lia]. }
 destruct Ret4 as (IP4 & SP4 & AX4 & Regs4 & Bytes4).
 pose proof (WindowFacts.original_after _ _ _ _ _ Keep3 Run4') as Keep4.
 assert (B4:forall x,x<buf-8-1032 \/ buf-8<=x -> byte t4 x=byte t3 x).
 { intros x X;apply Bytes4;unfold WalkSound.writable_window,WalkSound.top;rewrite SP3;
   apply Bool.not_true_is_false;rewrite andb_true_iff,Z.leb_le,Z.ltb_lt;lia. }
 assert (IP4':rip t4=w64(bias+Zip215.DecodedBytes.address+62)).
 { rewrite IP4;unfold WalkSound.top;rewrite SP3,Link3;symmetry;apply w64_small;lia. }
 assert (R4:forall g,g<>RAX -> g<>RSP -> g<>RDI -> g<>RSI -> In g SysV.callee_saved -> reg t4 g=reg t1 g).
 { intros g A B C D G;rewrite Regs4,Regs3,Saved2 by assumption;reflexivity. }
 assert (Slots:forall a,f-8-48<=a -> a+8<=f-8 -> load 8 t4 a=load 8 t1 a).
 { intros a A B;apply load_ext;intros i I;cbn in I;rewrite B4,Bytes3,Bytes2 by lia;reflexivity. }
 destruct (ScorerNative.tail perm policy bias (f-8)
   (WindowFacts.child_fit _ _ _ _ _ Image scorer_image) (WindowFacts.child_ro _ _ _ _ _ Image scorer_image)
   (fetch_text _ _ ltac:(left;reflexivity))
   ltac:(unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply read_stack;unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply write_stack;unfold ScorerNative.buffer,Rows.frame,sp in *;lia)
   ltac:(pose proof (WindowFacts.child_fit _ _ _ _ _ Image candidate_image);
     pose proof (WindowFacts.child_fit _ _ _ _ _ Image scatter_image);
     assert (0<Z.of_nat(length Zip215.CandidateBytes.symbol_bytes)) by (vm_compute;reflexivity);
     assert (0<Z.of_nat(length Zip215.ScatterBytes.symbol_bytes)) by (vm_compute;reflexivity);lia)
   t4 (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep4 scorer_image) IP4'
   ltac:(rewrite R4 by (try discriminate;cbn;tauto);exact BP1))
   as (t5 & Run5 & IP5 & SP5 & AX5 & DI5 & SI5 & DX5 & BP5 & BX5 & R125 & R135 & R145 & R155 & Bytes5).
 rewrite AX4,(R4 R12) in AX5 by (try discriminate;cbn;tauto);rewrite R121 in AX5.
 rewrite (R4 R13),R131,CX in DI5 by (try discriminate;cbn;tauto).
 rewrite (R4 R14),R141,R8' in SI5 by (try discriminate;cbn;tauto).
 rewrite (R4 R15),R151,R9' in DX5 by (try discriminate;cbn;tauto).
 rewrite Slots,S8 in BP5 by lia;rewrite Slots,S16 in BX5 by lia;rewrite Slots,S24 in R125 by lia.
 rewrite Slots,S32 in R135 by lia;rewrite Slots,S40 in R145 by lia;rewrite Slots,S48 in R155 by lia.
 pose proof (WindowFacts.original_after _ _ _ _ _ Keep4 Run5) as Keep5.
 assert (C5:forall x,~(buf-5600<=x<f-8) -> byte t5 x=byte c x).
 { intros x X;rewrite Bytes5,B4 by lia;apply C3,X. }
 assert (L5:forall a,f-8<=a -> load 8 t5 a=load 8 c a) by (intros a A;apply load_ext;intros i I;cbn in I;apply C5;lia).
 destruct Meta as [MCount MIdx].
 set (mask':=Z.land mask (reg c RDX mod 256) mod 2^32) in AX5.
 assert (Act:(0<BatchWindow.active e<=8)%nat) by (unfold BatchWindow.active;lia).
 assert (Desc:forall j,(j<8)%nat -> BatchWindow.index e j=Z.of_nat (Scatter.position e (BatchWindow.row e j))).
 { intros j J;unfold BatchWindow.index,Scatter.position,output_index;rewrite Z2Nat.id;[reflexivity|].
   apply (proj1 (ByteRanges.read_word_bound _ _ (Return.byte_bound e))). }
 assert (Idx5:forall j,(j<8)%nat -> ScatterNative.index t5 (f+856) j=Z.of_nat (Scatter.position e (BatchWindow.row e j))).
 { intros j J;unfold ScatterNative.index;rewrite L5 by lia;rewrite <-Desc by exact J;rewrite <-(MIdx j J).
   change (load 8 c (f+856+Z.of_nat j*8+8)=load 8 c (IndexStores.index_slot f j));unfold IndexStores.index_slot;f_equal;ring. }
 pose proof (out_ok _ Place) as OutFit;pose proof (out_stack _ Place) as OutApart.
 pose proof (WindowFacts.child_fit _ _ _ _ _ Image scatter_image) as XF.
 assert (XL:0<Z.of_nat(length Zip215.ScatterBytes.symbol_bytes)) by (vm_compute;reflexivity).
 destruct (ScatterNative.scattered (ScorePublishCore.scatter_permissions bias e) policy (bias+Zip215.ScatterBytes.address) (f+856) (f-8)
   (output e) (Z.of_nat (Scatter.count e)) mask'
   XF (WindowFacts.child_ro _ _ _ _ _ Image scatter_image) ltac:(intros j J;apply Permissions.within_spec;lia)
   ltac:(unfold Rows.frame,sp in *;lia) ltac:(unfold Rows.frame,sp in *;lia) OutFit
   ltac:(intros x X;cbn [ScorePublishCore.scatter_permissions G.readable];apply orb_true_iff;left;
     apply Permissions.within_spec;exact X)
   ltac:(intros x X;cbn [ScorePublishCore.scatter_permissions G.readable];apply orb_true_iff;right;
     apply Permissions.within_spec;exact X)
   ltac:(intros x X;apply store_policy_spec;right;right;exact X)
   ltac:(unfold ByteRanges.disjoint,MemoryGeometry.fits64,Rows.frame,sp in *;lia)
   ltac:(unfold ByteRanges.disjoint,MemoryGeometry.fits64,Rows.frame,sp in *;lia)
   ltac:(unfold mask';apply Z.mod_pos_bound;lia)
   t5 (BatchWindow.active e) (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep5 scatter_image)
   ltac:(rewrite IP5;symmetry;apply w64_small;lia) DI5 SI5 DX5 SP5 AX5
   ltac:(unfold ScatterNative.count;rewrite L5 by lia;replace (f+856+72) with (f+928) by ring;exact MCount) Act)
   as (k6 & t6 & Run6 & IP6 & SP6 & AX6 & Regs6 & Out6 & Others6).
 { intros i I;rewrite Idx5 by lia;destruct (proj1 Idx (BatchWindow.row e i) (BatchWindow.live_row e i remaining));lia. }
 { intros i k I K E;rewrite !Idx5 in E by lia;apply Nat2Z.inj in E.
   apply (proj2 Idx) in E;[|apply BatchWindow.live_row,remaining..].
   rewrite !BatchWindow.own_row in E by (unfold BatchWindow.active in *;lia);lia. }
 assert (Product:forall j A,(j<8)%nat -> eligible j -> PointEncoding.decodes (little_endian (key_bytes (HashLayout.row e j))) A ->
   represents_point true (point_values (ByteRanges.buffer_words (byte t2) buf) j)
     (Equations.verification_point (little_endian (s_bytes (HashLayout.row e j))) (challenge (HashLayout.row e j)) A)).
 { intros j A J On DecA;pose proof (Value2 j J) as V.
   assert (SD:D.signed_digits (byte t1) (scratch e+512) j=D.signed_digits (byte c) (scratch e+512) j).
   { unfold D.signed_digits;apply map_ext_in;intros k K;apply in_seq in K;rewrite Same1;[reflexivity|].
     destruct Apart;unfold ScorerNative.buffer,Rows.frame,sp,ByteRanges.disjoint in *;lia. }
   assert (LI:ScalarSpec.lane_input (ByteRanges.buffer_words (byte t1) f) j=ScalarSpec.lane_input (ByteRanges.buffer_words (byte c) f) j).
   { unfold ScalarSpec.lane_input;f_equal;apply map_ext;intro i;apply L1;lia. }
   pose proof (Sdigits j J) as Sd;cbv zeta in Sd;pose proof On as [S _].
   change (ScalarReject.original_scalar e (BatchWindow.row e j)) with (little_endian (s_bytes (HashLayout.row e j))) in Sd.
   rewrite (proj2 (Z.ltb_lt _ _) S) in Sd.
   rewrite SD,(proj2 Sd),LI,(Digest j J On) in V.
   assert (K:LadderTables.key e j=A).
   { unfold LadderTables.key;destruct (LadderTables.choice (BatchDecode.original_encoding false e j)) as [Dk|[Bad _]].
     - exact (PointEncoding.decodes_unique _ _ _ Dk DecA).
     - exfalso;exact (Bad A DecA). }
   rewrite K in V;exact V. }
 assert (Verdict:forall j,(j<8)%nat ->
   ((byte c (f+856+Z.of_nat j)=?1) && Z.testbit mask' (Z.of_nat j))=true <-> signature_accepts Equations.Zip215 (HashLayout.row e j)).
 { intros j J;unfold mask';rewrite Z.mod_pow2_bits_low,Z.land_spec by lia.
   change 256 with (2^8);rewrite Z.mod_pow2_bits_low by lia.
   rewrite !andb_true_iff,Z.eqb_eq.
   assert (Law:eligible j -> (Z.testbit mask (Z.of_nat j)=true <-> signature_accepts Equations.Zip215 (HashLayout.row e j))).
   { intros On;pose proof On as [S [[R DR] [A DecA]]].
     destruct (proj2 (proj2 Rrows) j R J DR) as [Rep Z1].
     pose proof (proj2 (Lanes j J)) as L4.
     rewrite (point_values_ext _ _ j RowsP J),(point_values_ext _ _ j RowsR J) in L4.
     rewrite (L4 _ R (Product j A J On DecA) Rep Z1).
     exact (Optimized.zip215_decoded _ A R S DecA DR). }
   split.
   - intros [F [M V]];assert (On:eligible j) by (apply (proj2 (Flags j J)),F);apply (Law On),M.
   - intros Acc;pose proof (Optimized.accepted_eligible _ _ Acc) as On;change (eligible j) in On.
     split;[apply (proj2 (Flags j J)),On|split;[apply (Law On),Acc|]].
     apply (proj2 (Valid j J)),(proj2 (RootDecision.signed_encoding true e j)).
     destruct On as [_ [[R DR] _]];exists R;exact DR. }
 pose proof (WindowFacts.original_after _ _ _ _ _ Keep5 Run6) as Keep6.
 exists (17+(n2+(3+(k4+12))))%nat,t5,k6,t6;split.
 { eapply Permissions.run_append;[exact Run1|eapply Permissions.run_append;[exact Run2|]].
   eapply Permissions.run_append;[exact Run3|eapply Permissions.run_append;[exact Run4'|exact Run5]]. }
 split;[exact Run6|split].
 { rewrite IP6,L5 by lia;exact Link. }
 split;[rewrite SP6;ring|split;[exact AX6|split]].
 { intros g G;destruct G as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite Regs6 by discriminate;assumption. }
 split.
 { intros j J;assert (JA:(j<BatchWindow.active e)%nat) by exact J.
   assert (JR:(j<BatchWindow.remaining e)%nat) by (unfold BatchWindow.active in J;lia).
   exists ((byte c (f+856+Z.of_nat j)=?1) && Z.testbit mask' (Z.of_nat j))%bool;split.
   - rewrite <-(BatchWindow.own_row e j JR),<-(Idx5 j ltac:(lia)),Out6 by exact JA.
     unfold ScatterNative.value,ScatterNative.flag;rewrite C5 by (unfold ScorerNative.buffer,Rows.frame,sp in *;lia).
     apply lane_value;[exact (proj1 (Flags j ltac:(lia)))|unfold mask';apply Z.mod_pos_bound;lia].
   - rewrite (Verdict j ltac:(lia));unfold HashLayout.row;rewrite BatchWindow.own_row by exact JR;reflexivity. }
 split;[|exact Keep6].
 intros x X Y;rewrite Others6.
 - apply C5;unfold ScorerNative.buffer,Rows.frame,sp in *;lia.
 - intros i I;rewrite Idx5 by lia;rewrite BatchWindow.own_row by (unfold BatchWindow.active in I;lia);apply Y,I.
Qed.
End Score.
