(* The table builder on the core machine: the entry, eight passes, seven
   cached additions and the epilogue, with the meaning of every stored row. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Images ByteRanges.
From Machine.core.theory Require Import Symbolic.
From Machine.core.theory Require Permissions SysV.
From Curve25519.group Require Import PrimeField Affine Representation SignedMultiple.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.CachedAdd Require Import CachedAddSpec.
From Ed25519Simd.CachedAdd Require Audit.
From Ed25519Simd.Decode Require NativeProduct DecoderBytes HelperBytes Decode.
From Ed25519Simd.KeyTable Require ObjectBytes CachedBytes Frame Image Rows NativeTable.
From Ed25519Simd.KeyTable Require IdentityAccess ReturnNative AddCall FieldNative StageNative PassNative.
Import ListNotations. Local Open Scope Z_scope.
Local Notation kernel:=NativeProduct.kernel.
Local Notation code:=ObjectBytes.symbol_bytes.
(* What the table builder knows about the point buffer after [d] cached
   additions, and the rows a pass stores, in terms of the input words [w]. *)
Definition multiple w (d:Z) v:=cache_bounds false v /\ forall j P,(j<8)%nat -> NativeTable.seed w j P ->
 represents_point true (point_values v j) (scale d P).
Lemma kernels:Rows.kernels_ok kernel.
Proof. split;[vm_compute;reflexivity|destruct op;vm_compute;reflexivity]. Qed.

Lemma keep_multiple w d s t : (forall n,(n<160)%nat -> t n=s n) -> multiple w d s -> multiple w d t.
Proof.
 intros E [B R];split.
 - intros i j N J;unfold cell;rewrite E by (change (i<20)%nat in N;lia);apply B;assumption.
 - intros j P J Input;rewrite (point_values_ext _ _ _ E J);apply R;assumption.
Qed.
Lemma scale_one P : scale 1 P=P.
Proof. change (plus P identity=P);now rewrite plus_comm,plus_identity. Qed.
Lemma first_multiple w : cache_bounds false w -> multiple w 1 w.
Proof. intro B;split;[exact B|intros j P J [R _];now rewrite scale_one]. Qed.

Lemma advance w d before after : cache_bounds false w -> multiple w d before ->
 cached_add_spec true true before (Rows.staged kernel w) after -> multiple w (d+1) after.
Proof.
 intros W [B Rep] [_ Spec];specialize(Spec (conj (split_cached_point _ B) (Rows.stage_bounds _ _ kernels W))).
 split;[apply strict_split;intros c j C J;apply Spec;assumption|].
 intros j P J [Input Z1];replace (d+1) with (Z.succ d) by lia;rewrite scale_succ,plus_comm.
 eapply represents_equivalent;[intros c C;rewrite coord_value by exact C;apply Spec;assumption|].
 apply add_represents;[apply Rep;[exact J|split;assumption]|apply Rows.staged_rep;auto using kernels].
Qed.

(* A row stored as [Rows] computes it from a multiple of the input. *)
Lemma row_value base d (pos:bool) m w v j : (j<8)%nat -> cache_bounds false w -> multiple w d v ->
 (forall i,(i<20)%nat -> NativeTable.stored base d pos m j i=Rows.row kernel v pos j i) ->
 NativeTable.row_value base d pos m w j.
Proof.
 intros J W [B Rep] E;split.
 - intros i I;rewrite E by exact I;apply Rows.row_bounds;auto using kernels.
 - intros P S;replace (scalar_cache false (NativeTable.stored base d pos m j)) with
     (scalar_cache false (Rows.row kernel v pos j)) by (apply NativeTable.cache_ext;intros;symmetry;apply E;assumption).
   apply Rows.row_rep;auto using kernels.
Qed.

(* [Rows] reads the first 160 words of the input. *)
Lemma column_ext w w' j i : (forall n,(n<160)%nat -> w n=w' n) -> (j<8)%nat -> (i<20)%nat ->
 Rows.column kernel w j i=Rows.column kernel w' j i.
Proof.
 intros E J I;unfold Rows.column,Rows.fields.
 assert (C:forall c k,(c<4)%nat -> (k<5)%nat -> Rows.coord w j c k=Rows.coord w' j c k).
 { intros c k C K;unfold Rows.coord,cell;apply E;lia. }
 assert (Q:(i/5<4)%nat) by (apply Nat.div_lt_upper_bound;lia).
 destruct (i/5)%nat as [|[|[|[|q]]]];try lia;cbn [Rows.fields Fields.compute Fields.field_op Fields.linear_op
   Fields.source Fields.rhs];unfold Fields.linear_result,Decode.mul,Power.apply_kernel;
   apply Instructions.run_ext;try reflexivity;intro r;unfold Power.feed;destruct (Kernels.constant r);try reflexivity;
   (destruct (Nat.ltb_spec r 5);[apply C;lia|]);(destruct (Nat.ltb_spec r 10);[first [reflexivity|apply C;lia]|reflexivity]).
Qed.
Lemma staged_ext w w' n : (forall n,(n<160)%nat -> w n=w' n) -> (n<120)%nat ->
 Rows.staged kernel w n=Rows.staged kernel w' n.
Proof.
 intros E N;set (i:=(n/8)%nat);set (j:=(n mod 8)%nat).
 assert (Q:n=(i*8+j)%nat) by (unfold i,j;pose proof (Nat.div_mod n 8);lia).
 assert (J:(j<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(i<15)%nat) by (unfold i;apply Nat.div_lt_upper_bound;lia).
 rewrite Q;change (cell (Rows.staged kernel w) i j=cell (Rows.staged kernel w') i j).
 rewrite !Rows.stage_cell by assumption;apply column_ext;[exact E|exact J|lia].
Qed.
Lemma row_ext w w' pos j i : (forall n,(n<160)%nat -> w n=w' n) -> (j<8)%nat -> (i<20)%nat ->
 Rows.row kernel w pos j i=Rows.row kernel w' pos j i.
Proof.
 intros E J I;unfold Rows.row;apply PassNative.eval_signed;[|exact J|exact I].
 intros j' i' J' I';apply column_ext;assumption.
Qed.

Lemma keep_row base d pos m m' w j : (forall i,(i<20)%nat -> NativeTable.stored base d pos m' j i=NativeTable.stored base d pos m j i) ->
 NativeTable.row_value base d pos m w j -> NativeTable.row_value base d pos m' w j.
Proof. intros E [B R];split;[intros i I;rewrite E by exact I;apply B,I|intros P S;rewrite (NativeTable.cache_ext _ _ E);apply R,S]. Qed.
Lemma stored_same base d (pos:bool) s t j i : (forall k,0<=k<8 ->
 byte t (base+(if pos then 1280+160*d else 1280-160*d)+2720*Z.of_nat j+8*Z.of_nat i+k)=
 byte s (base+(if pos then 1280+160*d else 1280-160*d)+2720*Z.of_nat j+8*Z.of_nat i+k)) ->
 NativeTable.stored base d pos (byte t) j i=NativeTable.stored base d pos (byte s) j i.
Proof.
 intro E;unfold NativeTable.stored,read_word;apply read_le_ext;intros k K.
 replace ((if pos then base+1280+160*d else base+1280-160*d)+2720*Z.of_nat j+8*Z.of_nat i+k) with
   (base+(if pos then 1280+160*d else 1280-160*d)+2720*Z.of_nat j+8*Z.of_nat i+k) by (destruct pos;ring).
 apply E;cbn in K;lia.
Qed.
(* Rows of different digits are apart. *)
Lemma other_digit dst k d (pos:bool) j i x : 0<=k<=8 -> 1<=d<=8 -> k<>d -> (j<8)%nat -> (i<20)%nat ->
 let y:=dst+(if pos then 1280+160*k else 1280-160*k)+2720*Z.of_nat j+8*Z.of_nat i in y<=x<y+8 ->
 ~PassNative.rows dst d x.
Proof. intros K D N J I y X (pos' & key & L & R);unfold PassNative.row,y in *;destruct pos,pos';lia. Qed.

Definition images:=[(ObjectBytes.address,code);(DecoderBytes.address,DecoderBytes.symbol_bytes);
 (HelperBytes.address,HelperBytes.symbol_bytes);(CachedBytes.address,CachedBytes.symbol_bytes)].

Section Builder.
Variables (bias sp pt dst:Z) (perm:G.permissions) (pol:policy).
Local Notation o:=(bias+ObjectBytes.address).
Local Notation a:=(bias+CachedBytes.address).
Local Notation stage:=(Frame.staging sp).
Local Notation input s:=(buffer_words (byte s) pt).
Hypotheses (place:Frame.placement [] 8 sp pt dst) (ro:readonly bias images pol)
 (text:BlockAccess.executable (G.executable perm) bias images)
 (fits:forall a bs,In (a,bs) images -> 0<=bias+a /\ bias+a+Z.of_nat(length bs)<=2^64)
 (callee:CachedAdd.Audit.call CachedBytes.symbol_bytes)
 (pack:forall d,1<=d<=8 -> PassNative.packing bias dst d perm pol)
 (read_point:forall x,pt<=x<pt+1280 -> G.readable perm x=true)
 (read_constants:forall x,bias+HelperBytes.address+0xde0<=x<bias+HelperBytes.address+0xe00 -> G.readable perm x=true)
 (read_literals:forall x,o+2048<=x<o+2280 -> G.readable perm x=true)
 (read_frame:forall x,stage-1360<=x<stage+960 -> G.readable perm x=true)
 (read_exit:forall x,sp-48<=x<sp+8 -> G.readable perm x=true)
 (writes:forall x,sp-2424<=x<sp \/ pt<=x<pt+1280 \/ dst<=x<dst+21760 -> writable pol x=true).

Local Lemma geometry : stage mod 64=0 /\ sp-2424<=stage-1360 /\ stage+960<=sp-48 /\ 0<=sp-2424 /\ sp+8<=2^64 /\
 0<=pt /\ pt+1280<=2^64 /\ pt mod 64=0 /\ 0<=dst /\ dst+21760<=2^64 /\
 (pt+1280<=dst \/ dst+21760<=pt) /\ (sp+8<=pt \/ pt+1280<=sp-2424) /\ (sp+8<=dst \/ dst+21760<=sp-2424).
Proof.
 destruct place as (SA & PA & _ & Stack & Point & Table & PT & SP & ST & _).
 destruct (Frame.frame_geometry sp SA) as (A & D & L & H).
 unfold Frame.stack_depth,MemoryGeometry.fits64,disjoint in *;cbn [Z.of_nat Pos.of_succ_nat] in *;lia.
Qed.
Local Lemma excluded a' bs x : In (a',bs) images -> bias+a'<=x<bias+a'+Z.of_nat(length bs) -> writable pol x=false.
Proof.
 intros M X;replace x with (bias+a'+Z.of_nat(Z.to_nat(x-(bias+a')))) by lia;apply (ro _ _ M);lia.
Qed.
Local Lemma apart a' bs lo hi : In (a',bs) images -> (forall x,lo<=x<hi -> writable pol x=true) -> lo<hi ->
 bias+a'+Z.of_nat(length bs)<=lo \/ hi<=bias+a'.
Proof.
 intros M W L.
 assert (N:0<Z.of_nat(length bs)) by (destruct M as [E|[E|[E|[E|[]]]]];injection E as <- <-;vm_compute;reflexivity).
 destruct (disjoint_of_exclusion (bias+a') (Z.of_nat(length bs)) lo (hi-lo) N ltac:(lia)) as [H|H];[|lia|lia].
 intros x X In;pose proof (W x ltac:(lia)) as T;rewrite (excluded _ _ x M In) in T;discriminate.
Qed.

(* The builder at the test of its digit counter after pass [d]. *)
Record reached s b (d:Z) : Prop:=Reached {
 at_test:rip b=w64(o+1947);
 frame_sp:reg b RSP=stage; frame_bp:reg b RBP=sp-8; source:reg b R12=pt;
 positive:reg b R13=dst+1280+160*d; negative:reg b R14=dst+1280-160*d;
 counter:reg b R15=d; mode:reg b RBX=8;
 mapped:images_ok bias images b;
 parent:forall x,Frame.keep sp pt dst x -> ~(sp-48<=x<sp) -> byte b x=byte s x;
 slots:load 8 b (sp-8)=reg s RBP /\ load 8 b (sp-16)=reg s RBX /\ load 8 b (sp-24)=reg s R12 /\
   load 8 b (sp-32)=reg s R13 /\ load 8 b (sp-40)=reg s R14 /\ load 8 b (sp-48)=reg s R15;
 cache:forall n,(n<120)%nat -> buffer_words (byte b) stage n=Rows.staged kernel (input s) n;
 centers:NativeTable.center dst (byte b);
 meaning:cache_bounds false (input s) -> multiple (input s) d (input b) /\ NativeTable.prior_rows dst d (byte b) (input s)
}.

Local Lemma subimages c : images_ok bias images c -> images_ok bias FieldNative.images c.
Proof. intros M a' bs In;apply M;destruct In as [E|[E|[E|[]]]];[left|right;left|right;right;left];exact E. Qed.
Local Lemma subreadonly : readonly bias FieldNative.images pol.
Proof. intros a' bs In;apply ro;destruct In as [E|[E|[E|[]]]];[left|right;left|right;right;left];exact E. Qed.
Local Lemma subtext : BlockAccess.executable (G.executable perm) bias FieldNative.images.
Proof. intros a' bs In;apply text;destruct In as [E|[E|[E|[]]]];[left|right;left|right;right;left];exact E. Qed.
Local Lemma builder_in : In (ObjectBytes.address,code) images. Proof. now left. Qed.
Local Lemma cached_in : In (CachedBytes.address,CachedBytes.symbol_bytes) images. Proof. now do 3 right;left. Qed.

Local Lemma code_ro : forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false.
Proof. exact (ro _ _ builder_in). Qed.
Local Lemma code_x : forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true.
Proof. exact (text _ _ builder_in). Qed.
Local Lemma added_ro : forall j,(j<length CachedBytes.symbol_bytes)%nat -> writable pol (a+Z.of_nat j)=false.
Proof. exact (ro _ _ cached_in). Qed.
Local Lemma added_x : forall x,a<=x<a+Z.of_nat(length CachedBytes.symbol_bytes) -> G.executable perm x=true.
Proof. intros x X;replace x with (a+Z.of_nat(Z.to_nat(x-a))) by lia;apply (text _ _ cached_in);lia. Qed.

Lemma rows_cells d x : 1<=d<=8 -> PassNative.rows dst d x -> dst+1280-1280<=x<dst+21760.
Proof. intros D (pos & key & K & R);unfold PassNative.row in R;destruct pos;lia. Qed.

Theorem next s b d : 1<=d<8 -> reached s b d ->
 exists k b',G.run perm pol k b=Some b' /\ reached s b' (d+1).
Proof.
 intros D [PC SP BP P B13 B14 B15 BX M Parent Slots Cache Center Meaning].
 destruct geometry as (SA & Low & High & SL & SH & PL & PH & PA & DL & DH & PD & SPt & SD).
 destruct (fits _ _ builder_in) as [FL FH];destruct (fits _ _ cached_in) as [CL CH].
 assert (Len:Z.of_nat(length code)=2280) by reflexivity.
 assert (Gap:CachedBytes.address+Z.of_nat(length CachedBytes.symbol_bytes)<=ObjectBytes.address) by (vm_compute;discriminate).
 assert (CF:=apart _ _ (stage-1360) (stage+960) cached_in ltac:(intros;apply writes;lia) ltac:(lia)).
 assert (CP:=apart _ _ pt (pt+1280) cached_in ltac:(intros;apply writes;lia) ltac:(lia)).
 destruct (M _ _ builder_in) as [Map _];destruct (M _ _ cached_in) as [Map' _].
 edestruct (AddCall.round bias pt stage dst d perm pol) as (k1 & c & Run1 & PC1 & C15 & C13 & C14 & CSP & C12 & CBX & CBP & Spec & Out1);
   try eassumption;try lia;try (intros;apply writes;lia);
   first [exact code_ro|exact code_x|exact added_ro|exact added_x|idtac].
 assert (Mc:images_ok bias images c) by exact (images_after _ _ _ _ _ _ ro M (Permissions.run_erases _ _ _ _ _ Run1)).
 edestruct (PassNative.pass bias pt stage dst (d+1) perm pol) with (c:=c) as (k2 & t & Run2 & PC2 & G2 & Rows2 & St2 & Out2);
   first [exact subreadonly|exact subtext|exact (subimages c Mc)|apply pack;lia|eassumption|lia|
     intros;apply read_frame;lia|intros;apply writes;lia|
     intros x X;apply writes;right;right;apply (rows_cells (d+1));[lia|exact X]|idtac].
 exists (k1+k2)%nat,t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run1 Run2)|].
 assert (Out:forall x,~(pt<=x<pt+1280) -> ~(stage-1360<=x<stage) -> ~(dst<=x<dst+21760) -> byte t x=byte b x).
 { intros x X Y Z;rewrite Out2 by first [left;lia|intro R;apply (rows_cells (d+1)) in R;lia|lia].
   apply Out1;assumption. }
 assert (OutRow:forall x,~PassNative.rows dst (d+1) x -> dst<=x<dst+21760 -> byte t x=byte b x).
 { intros x R X;rewrite Out2 by first [left;lia|exact R|lia];apply Out1;lia. }
 assert (Word:forall y,(y+8<=pt \/ pt+1280<=y) -> (y+8<=stage-1360 \/ stage<=y) -> (y+8<=dst \/ dst+21760<=y) ->
   load 8 t y=load 8 b y).
 { intros y A1 A2 A3;apply load_ext;intros q Q;apply Out;lia. }
 destruct Slots as (L1 & L2 & L3 & L4 & L5 & L6).
 constructor.
 - exact PC2.
 - rewrite G2 by discriminate;exact CSP.
 - rewrite G2,CBP by discriminate;exact BP.
 - rewrite G2 by discriminate;exact C12.
 - rewrite G2 by discriminate;exact C13.
 - rewrite G2 by discriminate;exact C14.
 - rewrite G2 by discriminate;exact C15.
 - rewrite G2,CBX by discriminate;exact BX.
 - exact (images_after _ _ _ _ _ _ ro Mc (Permissions.run_erases _ _ _ _ _ Run2)).
 - intros x K S;unfold Frame.keep in K;rewrite Out by lia;exact (Parent x K S).
 - rewrite !Word by lia;auto 6.
 - intros n N;rewrite <-(Cache n N);unfold buffer_words,read_word;apply read_le_ext;intros q Q.
   apply Out;cbn in Q;lia.
 - intros j i J I;unfold NativeTable.center;rewrite <-(Center j i J I);apply stored_same;intros q Q.
   apply OutRow;[eapply (other_digit dst 0 (d+1) true j i);[lia|lia|lia|exact J|exact I|cbv zeta;lia]|lia].
 - intros Bd;destruct (Meaning Bd) as [Mult Prior].
   assert (Mc':multiple (input s) (d+1) (input c)).
   { apply (advance _ _ _ _ Bd Mult);eapply spec_ext;[| | |exact Spec];intros;[reflexivity|symmetry;apply Cache;exact H|reflexivity]. }
   assert (Pt:forall n,(n<160)%nat -> input t n=input c n).
   { intros n N;unfold buffer_words,read_word;apply read_le_ext;intros q Q;apply Out2;
       [intro R;apply (rows_cells (d+1)) in R;cbn in Q;lia|cbn in Q;lia|left;lia]. }
   split;[exact (keep_multiple _ _ _ _ Pt Mc')|].
   intros k sign j K J;destruct (Z.eq_dec k (d+1)) as [->|Kd].
   + apply (row_value dst (d+1) sign (byte t) (input s) (input c) j J Bd Mc');intros i I;exact (Rows2 sign j i J I).
   + apply (keep_row dst k sign (byte b));[|apply Prior;[lia|exact J]].
     intros i I;apply stored_same;intros q Q;apply OutRow.
     * eapply (other_digit dst k (d+1) sign j i);[lia|lia|exact Kd|exact J|exact I|cbv zeta;lia].
     * destruct sign;lia.
Qed.
Theorem iterate n : forall d b s,1<=d -> d+Z.of_nat n<=8 -> reached s b d ->
 exists k t,G.run perm pol k b=Some t /\ reached s t (d+Z.of_nat n).
Proof.
 induction n as [|n IH];intros d b s L H R;[exists O,b;rewrite Z.add_0_r;split;[reflexivity|exact R]|].
 destruct (next s b d ltac:(lia) R) as (k1 & u & Run1 & U).
 destruct (IH (d+1) u s ltac:(lia) ltac:(lia) U) as (k2 & t & Run2 & T).
 exists (k1+k2)%nat,t;split;[exact (Permissions.run_append _ _ _ _ _ _ _ Run1 Run2)|].
 replace (d+Z.of_nat (S n)) with (d+1+Z.of_nat n) by lia;exact T.
Qed.

(* The first pass, after the entry. *)
Theorem first s a : images_ok bias images s -> rip a=w64(o+124) -> IdentityAccess.entered sp pt s a ->
 reg a R13=dst+1280+160 -> reg a R14=dst+1280-160 -> reg a R15=1 ->
 (forall j i,(j<8)%nat -> (i<20)%nat -> load 8 a (IdentityAccess.row dst j+8*Z.of_nat i)=Image.identity_word (Z.of_nat i)) ->
 (forall x,~(sp-48<=x<sp) -> ~(dst<=x<dst+21760) -> byte a x=byte s x) -> images_ok bias images a ->
 exists k b,G.run perm pol k a=Some b /\ reached s b 1.
Proof.
 intros Ms PC (ASP & ABP & AP & ABX & L1 & L2 & L3 & L4 & L5 & L6) A13 A14 A15 Rows0 Kept Ma.
 destruct geometry as (SA & Low & High & SL & SH & PL & PH & PA & DL & DH & PD & SPt & SD).
 edestruct (PassNative.pass bias pt stage dst 1 perm pol) with (c:=a) as (k & b & Run & PC1 & G1 & Rows1 & St1 & Out1);
   first [exact subreadonly|exact subtext|exact (subimages a Ma)|apply pack;lia|eassumption|lia|
     intros;apply read_frame;lia|intros;apply writes;lia|
     intros x X;apply writes;right;right;apply (rows_cells 1);[lia|exact X]|idtac].
 assert (Pt:forall n,(n<160)%nat -> input b n=input s n).
 { intros n N;unfold buffer_words,read_word;apply read_le_ext;intros q Q;cbn in Q.
   rewrite Out1,Kept;[reflexivity|lia|lia|intro R;apply (rows_cells 1) in R;lia|lia|right;lia]. }
 assert (Pa:forall n,(n<160)%nat -> input a n=input s n).
 { intros n N;unfold buffer_words,read_word;apply read_le_ext;intros q Q;cbn in Q;apply Kept;lia. }
 assert (Word:forall y,(y+8<=stage-24 \/ stage+960<=y) -> (y+8<=dst \/ dst+21760<=y) -> load 8 b y=load 8 a y).
 { intros y A1 A2;apply load_ext;intros q Q;apply Out1;[intro R;apply (rows_cells 1) in R;lia|lia|right;lia]. }
 exists k,b;split;[exact Run|constructor].
 - exact PC1.
 - rewrite G1 by discriminate;exact ASP.
 - rewrite G1 by discriminate;exact ABP.
 - rewrite G1 by discriminate;exact AP.
 - rewrite G1 by discriminate;rewrite A13;ring.
 - rewrite G1 by discriminate;rewrite A14;ring.
 - rewrite G1 by discriminate;exact A15.
 - rewrite G1 by discriminate;exact ABX.
 - exact (images_after _ _ _ _ _ _ ro Ma (Permissions.run_erases _ _ _ _ _ Run)).
 - intros x K S;unfold Frame.keep in K;rewrite Out1,Kept;
     [reflexivity|exact S|lia|intro R;apply (rows_cells 1) in R;lia|lia|right;lia].
 - rewrite !Word by lia;auto 6.
 - intros n N;rewrite (St1 eq_refl n N);apply staged_ext;[exact Pa|exact N].
 - intros j i J I;unfold NativeTable.center;rewrite <-(Rows0 j i J I);unfold NativeTable.stored,read_word;
   apply read_le_ext;intros q Q;cbn in Q.
   replace (dst+1280+160*0+2720*Z.of_nat j+8*Z.of_nat i+q) with (IdentityAccess.row dst j+8*Z.of_nat i+q)
     by (unfold IdentityAccess.row;ring).
   apply Out1;[eapply (other_digit dst 0 1 true j i);[lia|lia|lia|exact J|exact I|cbv zeta;unfold IdentityAccess.row;lia]
     |unfold IdentityAccess.row;lia|right;unfold IdentityAccess.row;lia].
 - intros Bd;assert (M1:multiple (input s) 1 (input a)) by (apply (keep_multiple _ _ (input s));[exact Pa|apply first_multiple,Bd]).
   split;[apply (keep_multiple _ _ (input s));[exact Pt|apply first_multiple,Bd]|].
   intros k' sign j K J;replace k' with 1 by lia.
   apply (row_value dst 1 sign (byte b) (input s) (input a) j J Bd M1);intros i I;exact (Rows1 sign j i J I).
Qed.

(* After the eighth pass the builder restores the caller's registers and returns. *)
Theorem finish s b : reached s b 8 ->
 exists t,G.run perm pol 11 b=Some t /\ rip t=load 8 s sp /\ reg t RSP=w64(sp+8) /\
 (forall g,In g SysV.callee_saved -> reg t g=reg s g) /\
 (forall x,Frame.keep sp pt dst x -> ~(sp-48<=x<sp) -> byte t x=byte s x) /\
 (load 8 t (sp-8)=reg s RBP /\ load 8 t (sp-16)=reg s RBX /\ load 8 t (sp-24)=reg s R12 /\
  load 8 t (sp-32)=reg s R13 /\ load 8 t (sp-40)=reg s R14 /\ load 8 t (sp-48)=reg s R15) /\
 NativeTable.contents dst (input s) (byte t).
Proof.
 intros [PC SP BP P B13 B14 B15 BX M Parent Slots Cache Center Meaning].
 destruct geometry as (SA & Low & High & SL & SH & PL & PH & PA & DL & DH & PD & SPt & SD).
 destruct (M _ _ builder_in) as [Map Fit].
 destruct (ReturnNative.returned bias sp perm pol Fit code_ro ltac:(lia) code_x read_exit b Map PC B15 BP)
   as (t & Run & IP & TSP & TBP & TBX & T12 & T13 & T14 & T15 & Same).
 destruct Slots as (L1 & L2 & L3 & L4 & L5 & L6).
 exists t;split;[exact Run|split;[|split;[exact TSP|split;[|split;[|split]]]]].
 - rewrite IP;apply load_ext;intros q Q;apply Parent;[unfold Frame.keep|];lia.
 - intros g [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];congruence.
 - intros x K S;rewrite Same;exact (Parent x K S).
 - assert (W:forall y,load 8 t y=load 8 b y) by (intros y;apply load_ext;intros;apply Same).
   rewrite !W;auto 6.
 - split;[intros j i J I;rewrite <-(Center j i J I);unfold NativeTable.stored,read_word;
     apply read_le_ext;intros q Q;apply Same|].
   intros Bd;destruct (Meaning Bd) as [_ Prior];intros k sign j K J.
   apply (keep_row dst k sign (byte b));[|apply Prior;[lia|exact J]].
   intros i I;apply stored_same;intros q Q;apply Same.
Qed.

(* The whole call: the entry fills the identity rows with stores only, then
   eight passes and seven cached additions build the table and the builder
   returns to its caller. *)
Theorem built s : images_ok bias images s -> rip s=w64(o+0) ->
 reg s RSP=sp -> reg s RDI=pt -> reg s RSI=dst -> reg s RDX=8 ->
 exists a,G.run (IdentityAccess.permissions bias) pol IdentityAccess.ticks s=Some a /\ NativeTable.center dst (byte a) /\
 exists n t,G.run perm pol n a=Some t /\ rip t=load 8 s sp /\ reg t RSP=w64(sp+8) /\
 (forall g,In g SysV.callee_saved -> reg t g=reg s g) /\
 (forall x,Frame.keep sp pt dst x -> ~(sp-48<=x<sp) -> byte t x=byte s x) /\
 (load 8 t (sp-8)=reg s RBP /\ load 8 t (sp-16)=reg s RBX /\ load 8 t (sp-24)=reg s R12 /\
  load 8 t (sp-32)=reg s R13 /\ load 8 t (sp-40)=reg s R14 /\ load 8 t (sp-48)=reg s R15) /\
 NativeTable.contents dst (input s) (byte t).
Proof.
 intros Ms PC SP DI SI DX.
 destruct geometry as (SA & Low & High & SL & SH & PL & PH & PA & DL & DH & PD & SPt & SD).
 destruct (Ms _ _ builder_in) as [Map Fit].
 destruct (IdentityAccess.initialize bias sp pt dst pol Fit code_ro ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(intros;apply writes;lia) ltac:(intros;apply writes;lia) ltac:(lia) s Map PC SP DI SI DX)
   as (a & Run & PCa & Ent & A13 & A14 & A15 & Rows0 & Kept).
 assert (Ma:images_ok bias images a) by exact (images_after _ _ _ _ _ _ ro Ms (Permissions.run_erases _ _ _ _ _ Run)).
 exists a;split;[exact Run|split].
 { intros j i J I;rewrite <-(Rows0 j i J I);unfold NativeTable.stored,read_word,IdentityAccess.row;
   apply read_le_ext;intros q Q;f_equal;ring. }
 destruct (first s a Ms PCa Ent A13 A14 A15 Rows0 Kept Ma) as (k1 & b1 & Run1 & R1).
 destruct (iterate 7 1 b1 s ltac:(lia) ltac:(cbn;lia) R1) as (k2 & b8 & Run2 & R8).
 replace (1+Z.of_nat 7) with 8 in R8 by reflexivity.
 destruct (finish s b8 R8) as (t & Run3 & Final).
 exists (k1+(k2+11))%nat,t;split;[|exact Final].
 eapply Permissions.run_append;[exact Run1|];eapply Permissions.run_append;[exact Run2|exact Run3].
Qed.
End Builder.
