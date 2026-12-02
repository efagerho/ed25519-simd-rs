(* From the decoder's CALL of the key finish (decoder offset 185): both
   coordinate finishes, the decoder's epilogue and the caller's six mask
   instructions (common+142), in one checked run on core states. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Images Symbolic.
From Machine.core.theory Require Permissions ByteRanges.
From Machine Require sym.regions.RegionAccess.
From Curve25519 Require Import Field Radix51 Edwards.
From Curve25519 Require Scalar.
From Curve25519.group Require Import PrimeField Affine Decompression Representation PointEncoding.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Decode Require Decode NativeProduct FieldLiterals DecoderBytes HelperBytes ProductAccess.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Return.
From Ed25519Simd.VerifyBatch Require BatchWindow BatchScalar ScalarInputs ScalarReject PrepareCopies BatchDecode Rows
 LoadedImage RootDecision DecodedRows ScalarReturn FinishEntry FinishNative DecoderCalls PrepareNative EligibleLanes
 DecoderRootCore DecoderRootAccess DecoderFinishCore DecoderSetupAccess DecoderExitAccess DecoderInputAccess DecoderPairCore.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=DecoderBytes.symbol_bytes.
Local Notation d:=DecoderBytes.address.
Local Notation kernel:=NativeProduct.kernel.

Definition block bs off n : list BlockWalk.instruction := match decode_block n [(0,bs)] off with Some ops=>ops | None=>[] end.
Definition key_call:=Eval vm_compute in block code 185 1.
Definition glue_test:=Eval vm_compute in block code 190 2.
Definition glue_args:=Eval vm_compute in block code 196 5.
Definition epilogue:=Eval vm_compute in block code 222 10.
Definition branch:=Eval vm_compute in block CommonBytes.symbol_bytes 142 6.
Lemma blocks : decode_block 1 [(0,code)] 185=Some key_call /\
 (decode_block 2 [(0,code)] 190=Some glue_test /\ decode_block 5 [(0,code)] 196=Some glue_args) /\
 decode_block 10 [(0,code)] 222=Some epilogue /\ decode_block 6 [(0,CommonBytes.symbol_bytes)] 142=Some branch.
Proof. vm_compute;repeat split. Qed.

Section Decoder.
Variables (bias:Z) (perm:G.permissions) (pol:policy).
Local Notation o:=(bias+d).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (code_ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (code_x:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true).

Lemma call_key top c : 8<=top /\ top<2^64 -> (forall x,top-8<=x<top -> writable pol x=true) ->
 loaded c o code -> rip c=w64(o+185) -> reg c RSP=top ->
 exists t,G.run perm pol 1 c=Some t /\ rip t=w64(o+901) /\ reg t RSP=top-8 /\ load 8 t (top-8)=w64(bias+(d+190)) /\
 (forall r,r<>RSP -> reg t r=reg c r) /\ (forall z j,lane t z j=lane c z j) /\ (forall k j,kbit t k j=kbit c k j) /\
 (forall x,x<top-8 \/ top<=x -> byte t x=byte c x).
Proof.
 intros Fr W M PC SP;pose proof fit as Fit;rename M into Map.
 symbolic Map Fit code_ro code_x (proj1 blocks).
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- load 8 _ _=_ => sym_eval;rewrite load_stored_same;f_equal;ring
 | |- _ => intros;sym_eval;reflexivity
 end.
Qed.

Lemma glue_signature top pt c : 8<=top /\ top+320<2^64 -> 0<=pt /\ pt+1280<2^64 ->
 (forall x,top-8<=x<top -> writable pol x=true) ->
 loaded c o code -> rip c=w64(bias+(d+190)) -> reg c RSP=top -> reg c R12=2 -> reg c RBX=pt ->
 exists t,G.run perm pol 7 c=Some t /\ rip t=w64(o+901) /\ reg t RSP=top-8 /\ load 8 t (top-8)=w64(bias+(d+222)) /\
 reg t R13=reg c RAX mod 2^32 /\ reg t RDI=pt+1280 /\ reg t RSI=top+320 /\ reg t R9=reg c R14 mod 2^32 /\
 (forall r,r<>RSP -> r<>R13 -> r<>RDI -> r<>RSI -> r<>R9 -> reg t r=reg c r) /\ (forall z j,lane t z j=lane c z j) /\
 (forall k j,kbit t k j=kbit c k j) /\ (forall x,x<top-8 \/ top<=x -> byte t x=byte c x).
Proof.
 intros Fr Pt W M PC SP Pair BX;pose proof fit as Fit;rename M into Map.
 assert (PC':rip c=w64(o+190)) by (rewrite PC;f_equal;ring).
 match goal with |- exists t,G.run ?p ?q 7 ?s=Some t /\ @?P t => change (exists t,G.run p q (2+5) s=Some t /\ P t) end.
 symbolic_then Map Fit code_ro code_x (proj1 (proj1 (proj2 blocks))).
 intros Run1 Map1.
 symbolic Map1 Fit code_ro code_x (proj2 (proj1 (proj2 blocks))).
 all: lazymatch goal with
 | |- rip _=_ => rewrite PC;f_equal;ring
 | |- load 8 _ _=_ => sym_eval;rewrite load_stored_same;f_equal;ring
 | |- _ => intros;sym_eval;reflexivity
 end.
Qed.

Lemma epilogue_return b c : 0<=b-32 /\ b+16<2^64 -> (forall x,b-32<=x<b+16 -> G.readable perm x=true) ->
 loaded c o code -> rip c=w64(bias+(d+222)) -> reg c RBP=b ->
 exists t,G.run perm pol 10 c=Some t /\ rip t=load 8 c (b+8) /\ reg t RSP=b+16 /\
 reg t RAX=Z.lor (Z.shiftl (reg c RAX mod 2^32) 8 mod 2^32) (reg c R13) mod 2^32 /\
 reg t RBP=load 8 c b /\ reg t RBX=load 8 c (b-8) /\ reg t R12=load 8 c (b-16) /\ reg t R13=load 8 c (b-24) /\
 reg t R14=load 8 c (b-32) /\ (forall r,r<>RAX -> r<>RSP -> r<>RBP -> r<>RBX -> r<>R12 -> r<>R13 -> r<>R14 -> reg t r=reg c r) /\
 (forall x,byte t x=byte c x).
Proof.
 intros Fr R M PC BP;pose proof fit as Fit;rename M into Map.
 assert (PC':rip c=w64(o+222)) by (rewrite PC;f_equal;ring).
 symbolic Map Fit code_ro code_x (proj1 (proj2 (proj2 blocks))).
 all: lazymatch goal with
 | |- rip _=_ => sym_eval;reflexivity
 | |- _ => intros;sym_eval;reflexivity
 end.
Qed.
End Decoder.

Section Common.
Variables (perm:G.permissions) (pol:policy) (oc:Z).
Local Notation cbs:=CommonBytes.symbol_bytes.
Hypotheses (fit:0<=oc /\ oc+Z.of_nat(length cbs)<=2^64)
 (cro:forall j,(j<length cbs)%nat -> writable pol (oc+Z.of_nat j)=false)
 (cx:forall j,(j<length cbs)%nat -> G.executable perm (oc+Z.of_nat j)=true).
Local Notation next:=EligibleLanes.next.
Lemma land_byte a b : 0<=b<256 -> 0<=Z.land a b<256.
Proof. intro B;rewrite <-(Z.mod_small b (2^8) B),<-Z.land_ones,Z.land_assoc,Z.land_ones by lia;apply Z.mod_pos_bound;lia. Qed.
Lemma branch_masks c f key sig scalar : loaded c oc cbs -> rip c=w64(oc+142) ->
 0<=f /\ f+80<2^64 -> (forall x,f+72<=x<f+73 -> writable pol x=true) ->
 reg c RAX=256*sig+key -> 0<=key<256 -> 0<=sig<256 -> reg c R13=f -> reg c R14=scalar -> 0<=scalar<2^32 ->
 exists t,G.run perm pol 6 c=Some t /\ rip t=w64(oc+next (Z.land (Z.land scalar key) sig)) /\
 reg t R14=Z.land (Z.land scalar key) sig /\ reg t R15=key /\ reg t RAX=sig /\ byte t (f+72)=sig /\
 (forall x,x<>f+72 -> byte t x=byte c x) /\ (forall r,r<>RAX -> r<>R14 -> r<>R15 -> reg t r=reg c r).
Proof.
 intros Map PC Fr Wr AX K S R13 R14 Sc.
 assert (Low:(256*sig+key) mod 256=key) by (replace (256*sig+key) with (key+sig*256) by ring;rewrite Z.mod_add,Z.mod_small;lia).
 assert (High:Z.shiftr (256*sig+key) 8 mod 2^32=sig).
 { rewrite Z.shiftr_div_pow2 by lia;change (2^8) with 256;replace (256*sig+key) with (key+sig*256) by ring.
   rewrite Z.div_add,Z.div_small,Z.add_0_l,Z.mod_small;lia. }
 pose proof (land_byte scalar key K) as A;pose proof (land_byte (Z.land scalar key) sig S) as B.
 symbolic Map fit cro cx (proj2 (proj2 (proj2 blocks))).
 all: rewrite ?Low,?High,?(Z.mod_small (Z.land scalar key) (2^32)),?(Z.mod_small (Z.land (Z.land scalar key) sig) (2^32)) by lia.
 all: lazymatch goal with
 | |- w64 (if _ then _ else _)=_ => unfold next;destruct (Z.land (Z.land scalar key) sig=?0);reflexivity
 | |- forall x,_ => intros;sym_eval;reflexivity
 | |- _ => rewrite ?Z.mod_small by lia;reflexivity
 end.
Qed.
End Common.

Section Math.
Context `{iteration:BatchWindow.t}.
Variables (sig:bool) (e:State.state).
Local Notation encoding j:=(BatchDecode.original_encoding sig e j).

(* One lane of a coordinate finish: valid exactly when the encoding decodes,
   and then the output represents the decoded point with Z=1. *)
Lemma lane_output j v t : BatchDecode.radix_digits v -> limbs v=encoding j mod 2^255 -> squared t ->
 Decode.value t=power (Decode.value (Decode.uv kernel v)) exponent ->
 let o:=Decode.finish kernel v (Z.testbit (encoding j) 255) t in
 (Decode.valid o=true <-> RootDecision.decodes sig e j) /\
 split_field (Decode.ox o) /\ split_field (Decode.oy o) /\ split_field (Decode.oz o) /\ split_field (Decode.ot o) /\
 Decode.oy o=v /\ Decode.value (Decode.oz o)=1%fp /\
 forall P,PointEncoding.decodes (encoding j) P -> Decode.value (Decode.ox o)=x P /\
   Decode.value (Decode.oy o)=y P /\ Decode.value (Decode.ot o)=(x P*y P)%fp.
Proof.
 intros Y L T Pow o.
 pose proof (Decode.finish_correct kernel v (Z.testbit (encoding j) 255) t (proj1 NativeProduct.multiplication)
   (proj1 DecoderCalls.squaring) (BatchDecode.digits_split _ Y) T Pow) as Spec;fold o in Spec.
 destruct Spec as (OX & OY & OZ & OT & VY & VZ & VT & Valid).
 assert (FY:Decode.value v=residue (encoding j mod 2^255)) by (unfold Decode.value;rewrite <-L;reflexivity).
 assert (Same:Decode.oy o=v) by reflexivity.
 split.
 { unfold RootDecision.decodes;destruct (Decode.valid o).
   - split;[intros _;exists (Decode.value (Decode.ox o));rewrite <-FY;exact (proj1 Valid)|reflexivity].
   - split;[discriminate|intros [a A];rewrite <-FY in A;contradiction (Valid a A)]. }
 do 6 (split;[assumption|]).
 intros P [YP SP].
 assert (XP:Decode.value (Decode.ox o)=x P).
 { destruct (Decode.valid o) eqn:V.
   - destruct Valid as [C S];eapply unique_signed_root;[exact C| |exact S|exact SP].
     rewrite FY,<-YP;apply on_edwards.
   - exfalso;apply (Valid (x P));rewrite FY,<-YP;apply on_edwards. }
 split;[exact XP|split;[rewrite VY,FY;exact (eq_sym YP)|rewrite VT,XP,FY,YP;reflexivity]].
Qed.

Lemma rows_geometry (w:nat->Z) :
 (forall j,(j<8)%nat -> exists v t,BatchDecode.radix_digits v /\ limbs v=encoding j mod 2^255 /\ squared t /\
   Decode.value t=power (Decode.value (Decode.uv kernel v)) exponent /\
   let o:=Decode.finish kernel v (Z.testbit (encoding j) 255) t in
   forall i,(i<5)%nat -> DecodedRows.coord w j 0 i=Decode.ox o i /\ DecodedRows.coord w j 1 i=Decode.oy o i /\
     DecodedRows.coord w j 2 i=Decode.oz o i /\ DecodedRows.coord w j 3 i=Decode.ot o i) ->
 DecodedRows.geometry sig e w.
Proof.
 intros Lanes.
 assert (Coord:forall j,(j<8)%nat -> exists v t,BatchDecode.radix_digits v /\ limbs v=encoding j mod 2^255 /\
   let o:=Decode.finish kernel v (Z.testbit (encoding j) 255) t in
   (forall c,(c<4)%nat -> split_field (fun i=>DecodedRows.coord w j c i)) /\
   (forall i,(i<5)%nat -> DecodedRows.coord w j 1 i=v i) /\
   Decode.value (fun i=>DecodedRows.coord w j 2 i)=1%fp /\
   forall P,PointEncoding.decodes (encoding j) P -> Decode.value (fun i=>DecodedRows.coord w j 0 i)=x P /\
     Decode.value (fun i=>DecodedRows.coord w j 1 i)=y P /\ Decode.value (fun i=>DecodedRows.coord w j 3 i)=(x P*y P)%fp).
 { intros j J;destruct (Lanes j J) as (v & t & Y & L & T & Pow & Rows);cbv zeta in Rows.
   destruct (lane_output j v t Y L T Pow) as (_ & OX & OY & OZ & OT & Oy & VZ & Pt);cbv zeta in *.
   set (o:=Decode.finish kernel v (Z.testbit (encoding j) 255) t) in *.
   assert (V:forall f g,(forall i,(i<5)%nat -> f i=g i) -> Decode.value f=Decode.value g).
   { intros f g E;unfold Decode.value;change (residue (limbs f)=residue (limbs g));rewrite (limbs_ext f g E);reflexivity. }
   exists v,t;split;[exact Y|split;[exact L|split;[|split;[|split]]]].
   - intros [|[|[|[|c]]]] C i I;try lia;destruct (Rows i I) as (R0 & R1 & R2 & R3).
     + rewrite R0;apply OX,I.
     + rewrite R1;apply OY,I.
     + rewrite R2;apply OZ,I.
     + rewrite R3;apply OT,I.
   - intros i I;rewrite (proj1 (proj2 (Rows i I))),Oy;reflexivity.
   - rewrite <-VZ;apply V;intros i I;apply (Rows i I).
   - intros P D;destruct (Pt P D) as (X & Yv & Tv);split;[|split].
     + rewrite <-X;apply V;intros i I;apply (Rows i I).
     + rewrite <-Yv;apply V;intros i I;apply (Rows i I).
     + rewrite <-Tv;apply V;intros i I;apply (Rows i I). }
 split;[|split].
 - intros i j I J;change (i<20)%nat in I;destruct (Coord j J) as (v & t & _ & _ & B & _).
   pose proof (Nat.div_mod i 5 ltac:(lia)) as D;pose proof (Nat.mod_upper_bound i 5 ltac:(lia)) as R.
   specialize (B (i/5)%nat ltac:(lia) (i mod 5)%nat R);unfold DecodedRows.coord in B;rewrite <-D in B.
   unfold split in B;lia.
 - intros j J;destruct (Coord j J) as (v & t & Y & L & _ & Y1 & _);cbv zeta.
   split;[intros i I;rewrite Y1 by exact I;apply Y,I|rewrite <-L;apply limbs_ext,Y1].
 - intros j P J D;destruct (Coord j J) as (v & t & _ & _ & _ & _ & Z1 & Pt).
   destruct (Pt P D) as (X & Yv & Tv).
   assert (F:forall c,(c<4)%nat -> residue (coordinate (point_values w j) c)=Decode.value (fun i=>DecodedRows.coord w j c i)).
   { intros c C;rewrite coord_value by exact C;reflexivity. }
   split;[|exact Z1].
   change ((residue (coordinate (point_values w j) 2)<>0%fp /\
     residue (coordinate (point_values w j) 0)=(x P*residue (coordinate (point_values w j) 2))%fp /\
     residue (coordinate (point_values w j) 1)=(y P*residue (coordinate (point_values w j) 2))%fp) /\
     (true=true -> residue (coordinate (point_values w j) 3)=(x P*y P*residue (coordinate (point_values w j) 2))%fp)).
   rewrite !F by lia;rewrite Z1,X,Yv,Tv.
   split;[split;[discriminate|split;ring]|intros _;ring].
Qed.
End Math.




Lemma live_byte m : 0<=m<256 -> (m<>0 <-> exists j,(j<8)%nat /\ Z.testbit m (Z.of_nat j)=true).
Proof.
 intro M;split.
 - intro N;exists (Z.to_nat (Z.log2 m)).
   assert (L:Z.log2 m<8) by (apply Z.log2_lt_pow2;lia).
   pose proof (Z.log2_nonneg m);split;[lia|rewrite Z2Nat.id by lia;apply Z.bit_log2;lia].
 - intros (j & _ & B) ->;rewrite Z.testbit_0_l in B;discriminate.
Qed.
Lemma pack_masks a b : 0<=a<256 -> 0<=b<256 ->
 Z.lor (Z.shiftl (a mod 2^32) 8 mod 2^32) b mod 2^32=256*a+b.
Proof.
 intros A B.
 rewrite (Z.mod_small a) by lia;rewrite Z.shiftl_mul_pow2 by lia;change (2^8) with 256.
 rewrite (Z.mod_small (a*256)) by lia.
 assert (D:Z.land (a*256) b=0).
 { apply Z.bits_inj';intros n N;rewrite Z.land_spec,Z.bits_0.
   change 256 with (2^8);rewrite Z.mul_pow2_bits by lia.
   destruct (Z.lt_ge_cases n 8) as [L|L];[rewrite Z.testbit_neg_r by lia;reflexivity|].
   rewrite <-(Z.mod_small b (2^8)) by lia;rewrite Z.mod_pow2_bits_high by lia;apply andb_false_r. }
 rewrite <-Z.lxor_lor,<-Z.add_nocarry_lxor by exact D.
 rewrite Z.mod_small by lia;ring.
Qed.
Lemma low_testbit a j : (j<8)%nat -> Z.testbit (a mod 2^32) (Z.of_nat j)=Z.testbit a (Z.of_nat j).
Proof. intro J;apply Z.mod_pow2_bits_low;lia. Qed.


Lemma u_ext h h' : (forall i,(i<5)%nat -> h i=h' i) ->
 forall i,DecompressionRadix51.u_digits h i=DecompressionRadix51.u_digits h' i.
Proof.
 intros H i;unfold DecompressionRadix51.u_digits,Radix51Digits.finite,DeferredCarry.carry,DecompressionRadix51.scaled_digit.
 destruct i as [|[|[|[|[|i]]]]];cbn [Radix51Digits.five];rewrite !H by lia;reflexivity.
Qed.
Lemma v_ext h h' : (forall i,(i<5)%nat -> h i=h' i) ->
 forall i,DecompressionRadix51.v_digits h i=DecompressionRadix51.v_digits h' i.
Proof.
 intros H i;unfold DecompressionRadix51.v_digits,Radix51Digits.finite,DeferredCarry.carry,DecompressionRadix51.biased_digit.
 destruct i as [|[|[|[|[|i]]]]];cbn [Radix51Digits.five];rewrite !(u_ext h h' H),!H by lia;reflexivity.
Qed.
Lemma yy_ext y y' : (forall i,(i<5)%nat -> y i=y' i) -> forall i,Decode.yy kernel y i=Decode.yy kernel y' i.
Proof. intros H;apply FinishNative.mul_ext;exact H. Qed.
Lemma uv_ext y y' : (forall i,(i<5)%nat -> y i=y' i) -> forall i,Decode.uv kernel y i=Decode.uv kernel y' i.
Proof.
 intros H;unfold Decode.uv;apply FinishNative.mul_ext;intros i I;[apply u_ext|apply v_ext];intros;apply yy_ext,H.
Qed.
Lemma value_ext f g : (forall i,(i<5)%nat -> f i=g i) -> Decode.value f=Decode.value g.
Proof. intro E;unfold Decode.value;change (residue (limbs f)=residue (limbs g));rewrite (limbs_ext f g E);reflexivity. Qed.

Section Pair.
Context `{iteration:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias:Z) (e:State.state).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation policy:=(Return.store_policy e).
Local Notation F:=(FinishEntry.frame pol e).
Local Notation T:=(FinishEntry.saved pol e).
Local Notation o:=(bias+d).
Local Notation oc:=(bias+CommonBytes.address).
Local Notation cbs:=CommonBytes.symbol_bytes.
Local Notation pt sig:=(BatchDecode.point e sig).

Definition finish_permissions sig:=Permissions.join (Permissions.join (DecoderRootCore.permissions pol bias e sig)
 (DecoderRootAccess.comparisons bias (BatchDecode.point e sig))) (DecoderFinishCore.permissions pol bias e sig).
Definition phases:=[DecoderInputAccess.entry bias;finish_permissions false;DecoderSetupAccess.glue bias;
 finish_permissions true;DecoderExitAccess.permissions bias T;DecoderPairCore.branch_permissions bias].

Lemma layout : 16384<=Return.sp e /\ Return.sp e+9<=2^64 /\ 0<=Return.scratch e /\ Return.scratch e+25344<=2^64 /\
 Return.scratch e mod 64=0 /\ (Return.scratch e+25344<=Return.sp e-16384 \/ Return.sp e-16384+16392<=Return.scratch e) /\
 T=Return.sp e-1120 /\ F mod 64=0 /\ T-40-63-640<=F<=T-40-640 /\ Rows.frame e=Return.sp e-1000 /\
 BatchScalar.common_top pol e=Return.sp e-1008.
Proof.
 destruct (LoadedImage.site_placement site) as [[[S0 S1] _] [[C0 C1] C2] _ Dis _ _].
 unfold ByteRanges.disjoint in Dis.
 assert (TT:T=Return.sp e-1120) by (unfold FinishEntry.saved,BatchScalar.common_top,Rows.frame,Return.sp;destruct pol;ring).
 assert (FF:F=(T-40)-(T-40) mod 64-640) by reflexivity.
 pose proof (Z.div_mod (T-40) 64 ltac:(lia)) as DM;pose proof (Z.mod_pos_bound (T-40) 64 ltac:(lia)) as MB.
 do 6 (split;[lia|]);split;[exact TT|split;[|split;[lia|split;[reflexivity|unfold BatchScalar.common_top,Rows.frame,Return.sp;destruct pol;ring]]]].
 rewrite FF;replace ((T-40)-(T-40) mod 64-640) with (((T-40)/64-10)*64) by lia;apply Z.mod_mul;lia.
Qed.

Lemma readonly_images : readonly bias ProductAccess.images policy.
Proof.
 intros a bs Here j J;apply not_true_is_false;intro Write.
 apply (LoadedImage.immutable _ _ _ _ (LoadedImage.site_image site) (bias+a+Z.of_nat j)).
 - left;exists a,bs;split;[|unfold LoadedImage.extent;lia].
   destruct Here as [E|[E|[]]];injection E as <- <-;[apply BatchDecode.decode_in|apply BatchDecode.helper_in].
 - now apply Return.store_policy_spec.
Qed.

(* Bytes the caller does not lend keep their image values in every reached state. *)
Definition original (t:State.state):=forall x,~Return.writable e x -> byte t x=byte e x.
Lemma original_run p n t u : original t -> G.run p policy n t=Some u -> original u.
Proof.
 intros O Run x X;rewrite (run_outside _ _ _ _ _ Run x);[apply O,X|].
 apply not_true_is_false;intro W;apply X,Return.store_policy_spec,W.
Qed.
Lemma mapped t : original t -> images_ok bias ProductAccess.images t /\ loaded t oc cbs /\
 (0<=oc /\ oc+Z.of_nat(length cbs)<=2^64) /\ forall j,(j<length cbs)%nat -> writable policy (oc+Z.of_nat j)=false.
Proof.
 intro O.
 assert (Sym:forall a bs,In (a,bs) (LoadedImage.children pol) -> loaded t (bias+a) bs /\
   (0<=bias+a /\ bias+a+Z.of_nat(length bs)<=2^64) /\ forall j,(j<length bs)%nat -> writable policy (bias+a+Z.of_nat j)=false).
 { intros a bs C;destruct (LoadedImage.symbols _ _ _ _ (LoadedImage.site_image site) _ _ C) as [Fit Map].
   assert (RO:forall x,bias+a<=x<bias+a+Z.of_nat(length bs) -> ~Return.writable e x).
   { intros x X;apply (LoadedImage.immutable _ _ _ _ (LoadedImage.site_image site));left;exists a,bs;split;[exact C|exact X]. }
   split;[intros i I;unfold loaded;rewrite O by (apply RO;lia);apply Map,I|split;[exact Fit|]].
   intros j J;apply not_true_is_false;intro W;apply (RO (bias+a+Z.of_nat j));[lia|apply Return.store_policy_spec,W]. }
 split;[|destruct (Sym _ _ (BatchScalar.in_common pol)) as (M & Fit & RO);exact (conj M (conj Fit RO))].
 intros a bs [E|[E|[]]];injection E as <- <-.
 - destruct (Sym _ _ (BatchDecode.decode_in pol)) as (M & Fit & _);exact (conj M Fit).
 - destruct (Sym _ _ (BatchDecode.helper_in pol)) as (M & Fit & _);exact (conj M Fit).
Qed.


Lemma finish_reads (sig:bool) pw : pw=F+(if sig then 320 else 0) -> let p:=finish_permissions sig in let pt:=BatchDecode.point e sig in
 (forall x,pt<=x<pt+640 -> G.readable p x=true) /\ (forall x,pt+960<=x<pt+1280 -> G.readable p x=true) /\
 (forall x,pw<=x<pw+320 -> G.readable p x=true) /\ (forall x,F-8-24<=x<F-8+8 -> G.readable p x=true) /\
 (forall x,o+2944<=x<o+2984 -> G.readable p x=true) /\
 (forall x,bias+HelperBytes.address+3616<=x<bias+HelperBytes.address+3656 -> G.readable p x=true).
Proof.
 intros PW;subst pw;assert (L:KeySquare.link_slot pol e=F-8) by reflexivity.
 destruct sig;cbv zeta;(repeat split);intros x X;
 unfold finish_permissions,DecoderRootCore.permissions,DecoderFinishCore.permissions;rewrite ?L;
 cbn [G.readable Permissions.join DecoderRootAccess.permissions DecoderRootAccess.comparisons DecoderInputAccess.permissions
   DecoderCoordinateAccess.permissions RegionAccess.in_regions DecoderRootAccess.ranges DecoderCoordinateAccess.ranges existsb
   DecoderFinish.power_offset] in *;
 unfold Permissions.within;rewrite ?Bool.orb_true_iff,?Bool.andb_true_iff,?Z.leb_le,?Z.ltb_lt;lia.
Qed.
Lemma finish_exec (sig:bool) : BlockAccess.executable (G.executable (finish_permissions sig)) bias ProductAccess.images.
Proof.
 intros a bs Mb j J;cbn [G.executable Permissions.join finish_permissions DecoderRootCore.permissions DecoderRootAccess.permissions].
 rewrite (BlockAccess.mapped_executable bias ProductAccess.images a bs Mb j J);reflexivity.
Qed.

Lemma transfer c s t (sig:bool) pw : FinishEntry.entry pol bias e c s -> pw=F+(if sig then 320 else 0) ->
 (forall x,BatchDecode.point e sig<=x<BatchDecode.point e sig+1280 \/ pw<=x<pw+320 -> byte t x=byte s x) ->
 forall j,(j<8)%nat -> let y:=FinishNative.slot (BatchDecode.point e sig) t 1 j in let tt:=FinishNative.power_row pw t j in
 (split_field y /\ squared tt /\ forall i,(i<5)%nat ->
   FinishNative.slot (BatchDecode.point e sig) t 0 j i=DecompressionRadix51.u_digits (Decode.yy kernel y) i /\
   FinishNative.slot (BatchDecode.point e sig) t 3 j i=Decode.uv kernel y i) /\
 BatchDecode.radix_digits y /\ limbs y=BatchDecode.original_encoding sig e j mod 2^255 /\
 Decode.value tt=power (Decode.value (Decode.uv kernel y)) exponent.
Proof.
 intros E PW Same j J y tt.
 pose proof (FinishEntry.inputs _ _ _ _ _ E sig j J) as H;cbv zeta in H;rewrite <-PW in H.
 destruct H as (Y & L & T & V & U).
 set (pt:=BatchDecode.point e sig) in *.
 assert (Ld:forall a,(pt<=a /\ a+8<=pt+1280) \/ (pw<=a /\ a+8<=pw+320) -> load 8 t a=load 8 s a).
 { intros a A;apply load_ext;intros k K;apply Same;lia. }
 assert (Ey:forall i,(i<5)%nat -> y i=FinishEntry.row s (pt+320) j i).
 { intros i I;unfold y,FinishNative.slot,FinishEntry.row;rewrite Ld by lia;f_equal;lia. }
 assert (Et:forall i,(i<5)%nat -> tt i=FinishEntry.row s pw j i).
 { intros i I;unfold tt,FinishNative.power_row,FinishEntry.row;apply Ld;lia. }
 assert (E0:forall i,(i<5)%nat -> FinishNative.slot pt t 0 j i=FinishEntry.row s pt j i).
 { intros i I;unfold FinishNative.slot,FinishEntry.row;rewrite Ld by lia;f_equal;lia. }
 assert (E3:forall i,(i<5)%nat -> FinishNative.slot pt t 3 j i=FinishEntry.row s (pt+960) j i).
 { intros i I;unfold FinishNative.slot,FinishEntry.row;rewrite Ld by lia;f_equal;lia. }
 assert (Back:forall i,(i<5)%nat -> FinishEntry.row s (pt+320) j i=y i) by (intros;symmetry;apply Ey;assumption).
 split;[split;[|split]|split;[|split]].
 - intros i I;rewrite Ey by exact I;exact (BatchDecode.digits_split _ Y i I).
 - intros i I;rewrite Et by exact I;apply T,I.
 - intros i I;rewrite E0,E3 by exact I;destruct (U i I) as [U0 U3];rewrite U0,U3;split.
   + apply u_ext;intros k K;apply yy_ext,Back.
   + apply uv_ext,Back.
 - intros i I;rewrite Ey by exact I;apply Y,I.
 - rewrite (limbs_ext y (FinishEntry.row s (pt+320) j) Ey);exact L.
 - rewrite (value_ext tt (FinishEntry.row s pw j) Et),V.
   rewrite (value_ext (Decode.uv kernel y) (Decode.uv kernel (FinishEntry.row s (pt+320) j)) (fun i I=>uv_ext _ _ Ey i)).
   reflexivity.
Qed.

Lemma coord_slot m pt j c i : (c<4)%nat -> (i<5)%nat -> (j<8)%nat ->
 DecodedRows.coord (ByteRanges.buffer_words (State.byte m) pt) j c i=FinishNative.slot pt m c j i.
Proof.
 intros C I J;unfold DecodedRows.coord,Wide51.cell,ByteRanges.buffer_words,FinishNative.slot.
 change (ByteRanges.read_word (State.byte m)) with (load 8 m);f_equal;lia.
Qed.

Theorem finished c s : ScalarReturn.scalar_return pol bias e c -> FinishEntry.entry pol bias e c s ->
 exists n u,G.run (Permissions.union phases) policy n s=Some u /\ EligibleLanes.post pol bias e c u.
Proof.
 intros R E.
 destruct layout as (Lsp0 & Lsp1 & Lsc0 & Lsc1 & SCA & Dis & TT & FA & FB & FR & CT).
 pose proof readonly_images as RO.
 assert (WS:forall x,Return.sp e-16384<=x<Return.sp e -> State.writable policy x=true)
   by (intros x X;apply Return.store_policy_spec;unfold Return.writable,Return.span;lia).
 assert (WP:forall x,Return.scratch e<=x<Return.scratch e+25344 -> State.writable policy x=true)
   by (intros x X;apply Return.store_policy_spec;unfold Return.writable,Return.span;lia).
 assert (O0:original s).
 { intros x X;rewrite (FinishEntry.kept _ _ _ _ _ E x);[apply (ScalarReturn.original _ _ _ _ R),X|].
   intro Wr;apply X;unfold FinishEntry.written in Wr;unfold Return.writable,Return.span;rewrite CT in Wr;lia. }
 assert (PK:BatchDecode.point e false=Return.scratch e+1024) by reflexivity.
 assert (PS:BatchDecode.point e true=Return.scratch e+2304) by reflexivity.
 set (pk:=BatchDecode.point e false) in *;set (ps:=BatchDecode.point e true) in *.
 assert (PKA:pk mod 64=0) by (rewrite PK;apply DecoderCalls.aligned_plus;[exact SCA|reflexivity]).
 assert (PSA:ps mod 64=0) by (rewrite PS;apply DecoderCalls.aligned_plus;[exact SCA|reflexivity]).
 destruct (mapped s O0) as (M0 & _ & FitC & ROC).
 assert (FitD:0<=o /\ o+Z.of_nat(length code)<=2^64) by exact (proj2 (M0 _ _ (or_introl eq_refl))).
 assert (ROD:forall j,(j<length code)%nat -> State.writable policy (o+Z.of_nat j)=false)
   by (intros j J;exact (RO _ _ (or_introl eq_refl) j J)).
 assert (Dmap:forall t,original t -> loaded t o code)
   by (intros t Ot;destruct (mapped t Ot) as [Mt _];exact (proj1 (Mt _ _ (or_introl eq_refl)))).
 pose proof E as Ent;destruct Ent as [_ PC0 SPs [BX0 DI0] SI0 Pair0 BP0 R9s Signs C0 _ Ret0 [S8 [S16 [S24 [S32 S40]]]] Staged0 Kept0].
 (* 185: CALL the key finish *)
 destruct (call_key bias (DecoderInputAccess.entry bias) policy FitD ROD
   (fun j J=>DecoderInputAccess.fetch bias _ j J) F s ltac:(lia) ltac:(intros x X;apply WS;lia) (Dmap s O0) PC0 SPs)
   as (s1 & X1 & PC1 & SP1 & Ret1 & G1 & L1 & K1 & B1).
 pose proof (original_run _ _ _ _ O0 X1) as O1.
 destruct (finish_reads false F ltac:(cbn;ring)) as (Ra1 & Rb1 & Rc1 & Rd1 & Re1 & Rf1);cbv zeta in *.
 assert (T1:=transfer c s s1 false F E ltac:(cbn;ring) ltac:(intros x X;apply B1;lia)).
 destruct (FinishNative.finish bias (F-8) pk F 190 (finish_permissions false) policy RO (finish_exec false)
   ltac:(lia) ltac:(lia) PKA ltac:(lia) FA ltac:(lia) ltac:(lia) ltac:(lia) Ra1 Rb1 Rc1 Rd1 Re1 Rf1
   ltac:(intros x X;apply WP;lia) ltac:(intros x X;apply WS;lia) s1 (proj1 (mapped s1 O1)) PC1 SP1 Ret1
   ltac:(rewrite G1 by discriminate;exact DI0) ltac:(rewrite G1 by discriminate;exact SI0)
   (fun j k K=>eq_trans (L1 _ _) (C0 j k K)) (fun j J=>proj1 (T1 j J)))
   as (n2 & s2 & X2 & PC2 & SP2 & G2 & AX2 & C2 & Out2 & B2).
 pose proof (original_run _ _ _ _ O1 X2) as O2.
 (* 190: the glue *)
 assert (GX:forall j,(j<length code)%nat -> G.executable (DecoderSetupAccess.glue bias) (o+Z.of_nat j)=true)
   by (intros j J;apply Permissions.within_spec;lia).
 destruct (glue_signature bias (DecoderSetupAccess.glue bias) policy FitD ROD GX F pk s2 ltac:(lia) ltac:(lia)
   ltac:(intros x X;apply WS;lia) (Dmap s2 O2) PC2 ltac:(rewrite SP2;ring)
   ltac:(rewrite G2,G1 by discriminate;exact Pair0) ltac:(rewrite G2,G1 by discriminate;exact BX0))
   as (s3 & X3 & PC3 & SP3 & Ret3 & R13_3 & DI3 & SI3 & R9_3 & G3 & L3 & K3 & B3).
 pose proof (original_run _ _ _ _ O2 X3) as O3.
 (* 901: the signature finish *)
 destruct (finish_reads true (F+320) ltac:(cbn;ring)) as (Ra3 & Rb3 & Rc3 & Rd3 & Re3 & Rf3);cbv zeta in *.
 assert (T3:=transfer c s s3 true (F+320) E ltac:(cbn;ring) ltac:(intros x X;rewrite B3,B2,B1 by lia;reflexivity)).
 destruct (FinishNative.finish bias (F-8) ps (F+320) 222 (finish_permissions true) policy RO (finish_exec true)
   ltac:(lia) ltac:(lia) PSA ltac:(lia) ltac:(apply DecoderCalls.aligned_plus;[exact FA|reflexivity])
   ltac:(lia) ltac:(lia) ltac:(lia) Ra3 Rb3 Rc3 Rd3 Re3 Rf3
   ltac:(intros x X;apply WP;lia) ltac:(intros x X;apply WS;lia) s3 (proj1 (mapped s3 O3)) PC3 SP3 Ret3
   ltac:(rewrite DI3;lia) SI3 (fun j k K=>eq_trans (L3 _ _) (C2 j k K)) (fun j J=>proj1 (T3 j J)))
   as (n4 & s4 & X4 & PC4 & SP4 & G4 & AX4 & C4 & Out4 & B4).
 pose proof (original_run _ _ _ _ O3 X4) as O4.
 (* 222: the epilogue *)
 assert (EX:forall j,(j<length code)%nat -> G.executable (DecoderExitAccess.permissions bias T) (o+Z.of_nat j)=true)
   by (intros j J;apply (BlockAccess.image_member bias ProductAccess.images d code);[left;reflexivity|lia]).
 assert (RX:forall x,T-8-32<=x<T-8+16 -> G.readable (DecoderExitAccess.permissions bias T) x=true)
   by (intros x X;apply Permissions.within_spec;lia).
 assert (BP4:reg s4 RBP=T-8).
 { rewrite G4 by discriminate;rewrite G3 by discriminate;rewrite G2,G1 by discriminate;exact BP0. }
 destruct (epilogue_return bias (DecoderExitAccess.permissions bias T) policy FitD ROD EX (T-8) s4 ltac:(lia) RX
   (Dmap s4 O4) PC4 BP4) as (s5 & X5 & PC5 & SP5 & AX5 & BP5 & BX5 & R12_5 & R13_5 & R14_5 & G5 & B5).
 pose proof (original_run _ _ _ _ O4 X5) as O5.
 (* common+142: the caller's mask instructions *)
 destruct (mapped s5 O5) as (_ & MapC5 & _ & _).
 assert (CX:forall j,(j<length cbs)%nat -> G.executable (DecoderPairCore.branch_permissions bias) (oc+Z.of_nat j)=true)
   by (intros j J;exact (BlockAccess.text_executable _ _ j J)).
 assert (BT:forall x,T-40<=x<T+8 -> byte s4 x=byte s x) by (intros x X;rewrite B4,B3,B2,B1 by lia;reflexivity).
 assert (LT:forall a,T-40<=a -> a+8<=T+8 -> load 8 s4 a=load 8 s a) by (intros a A1 A2;apply load_ext;intros k K;apply BT;lia).
 pose proof (ScalarReturn.scalar_mask _ _ _ _ R) as SCm.
 assert (PC5':rip s5=w64(oc+142)) by (rewrite PC5;replace (T-8+8) with T by ring;rewrite LT by lia;exact Ret0).
 assert (AX5':reg s5 RAX=256*reg s4 RAX+reg s2 RAX).
 { rewrite AX5;rewrite (G4 R13) by discriminate;rewrite R13_3,(Z.mod_small (reg s2 RAX)) by lia;apply pack_masks;lia. }
 assert (R13_5':reg s5 R13=Rows.frame e+768).
 { rewrite R13_5;replace (T-8-24) with (T-32) by ring;rewrite LT by lia;rewrite S32;exact (ScalarReturn.prepared _ _ _ _ R). }
 assert (R14_5':reg s5 R14=reg c RAX) by (rewrite R14_5;replace (T-8-32) with (T-40) by ring;rewrite LT by lia;exact S40).
 destruct (branch_masks (DecoderPairCore.branch_permissions bias) policy oc FitC ROC CX s5 (Rows.frame e+768)
   (reg s2 RAX) (reg s4 RAX) (reg c RAX) MapC5 PC5' ltac:(lia) ltac:(intros x X;apply WS;lia) AX5' AX2 AX4 R13_5' R14_5'
   ltac:(lia)) as (u & X6 & PC6 & R14_6 & R15_6 & AX6 & By6 & B6 & G6).
 exists (1+(n2+(7+(n4+(10+6)))))%nat,u;split.
 { eapply Permissions.run_append;[eapply Permissions.run_member;[|exact X1];cbn [phases In];tauto|].
   eapply Permissions.run_append;[eapply Permissions.run_member;[|exact X2];cbn [phases In];tauto|].
   eapply Permissions.run_append;[eapply Permissions.run_member;[|exact X3];cbn [phases In];tauto|].
   eapply Permissions.run_append;[eapply Permissions.run_member;[|exact X4];cbn [phases In];tauto|].
   eapply Permissions.run_append;[eapply Permissions.run_member;[|exact X5];cbn [phases In];tauto|].
   eapply Permissions.run_member;[|exact X6];cbn [phases In];tauto. }
 (* bytes *)
 assert (BK:forall x,pk<=x<pk+1280 -> byte u x=byte s2 x) by (intros x X;rewrite B6,B5,B4,B3 by lia;reflexivity).
 assert (BS:forall x,ps<=x<ps+1280 -> byte u x=byte s4 x) by (intros x X;rewrite B6,B5 by lia;reflexivity).
 assert (BU:forall x,~(pk<=x<pk+1280) -> ~(ps<=x<ps+1280) -> ~(F-32<=x<F) -> x<>Rows.frame e+840 -> byte u x=byte s x)
   by (intros x Y1 Y2 Y3 Y4;rewrite B6,B5,B4,B3,B2,B1 by lia;reflexivity).
 assert (SK:forall k j i,(k<4)%nat -> (j<8)%nat -> (i<5)%nat -> FinishNative.slot pk u k j i=FinishNative.slot pk s2 k j i)
   by (intros k j i K J I;unfold FinishNative.slot;apply load_ext;intros m Mm;apply BK;lia).
 assert (SS:forall k j i,(k<4)%nat -> (j<8)%nat -> (i<5)%nat -> FinishNative.slot ps u k j i=FinishNative.slot ps s4 k j i)
   by (intros k j i K J I;unfold FinishNative.slot;apply load_ext;intros m Mm;apply BS;lia).
 (* signs *)
 assert (SgK:forall j,(j<8)%nat -> Z.testbit (reg s1 R9) (Z.of_nat j)=Z.testbit (BatchDecode.original_encoding false e j) 255).
 { intros j J;rewrite G1 by discriminate;rewrite R9s;exact (Signs false j J). }
 assert (SgS:forall j,(j<8)%nat -> Z.testbit (reg s3 R9) (Z.of_nat j)=Z.testbit (BatchDecode.original_encoding true e j) 255).
 { intros j J;rewrite R9_3,low_testbit by exact J;rewrite G2,G1 by discriminate;exact (Signs true j J). }
 assert (KB:forall j,(j<8)%nat -> Z.testbit (reg s2 RAX) (Z.of_nat j)=true <-> RootDecision.decodes false e j).
 { intros j J;destruct (Out2 j J) as [V _];cbv zeta in V;rewrite V,(SgK j J).
   destruct (T1 j J) as ((_ & Sq & _) & Y & L & Vt);exact (proj1 (lane_output false e j _ _ Y L Sq Vt)). }
 assert (SB:forall j,(j<8)%nat -> Z.testbit (reg s4 RAX) (Z.of_nat j)=true <-> RootDecision.decodes true e j).
 { intros j J;destruct (Out4 j J) as [V _];cbv zeta in V;rewrite V,(SgS j J).
   destruct (T3 j J) as ((_ & Sq & _) & Y & L & Vt);exact (proj1 (lane_output true e j _ _ Y L Sq Vt)). }
 pose proof (land_byte (Z.land (reg c RAX) (reg s2 RAX)) (reg s4 RAX) AX4) as MB.
 assert (Bit:forall j,(j<8)%nat -> Z.testbit (reg u R14) (Z.of_nat j)=true <-> EligibleLanes.candidate e j).
 { intros j J;rewrite R14_6,!Z.land_spec,!Bool.andb_true_iff,(ScalarReturn.scalar_bits _ _ _ _ R j J),(KB j J),(SB j J).
   unfold EligibleLanes.candidate;tauto. }
 assert (Sig840:Rows.frame e+840=Rows.frame e+768+72) by ring.
 constructor.
 - rewrite R14_6;exact PC6.
 - rewrite R14_6;exact MB.
 - exact Bit.
 - rewrite R14_6 in Bit|-*;rewrite (live_byte _ MB).
   split;intros (j & J & H);exists j;split;try exact J;apply (Bit j J);exact H.
 - rewrite Sig840,By6,AX6;reflexivity.
 - intros j J;rewrite Sig840,By6;exact (SB j J).
 - intros j J;rewrite R15_6;exact (KB j J).
 - rewrite G6 by discriminate;rewrite BP5;rewrite LT by lia;exact S8.
 - rewrite G6 by discriminate;rewrite BX5;replace (T-8-8) with (T-16) by ring;rewrite LT by lia;rewrite S16.
   exact (ScalarReturn.scratch_base _ _ _ _ R).
 - rewrite G6 by discriminate;rewrite R12_5;replace (T-8-16) with (T-24) by ring;rewrite LT by lia;rewrite S24.
   exact (ScalarReturn.identity _ _ _ _ R).
 - rewrite G6 by discriminate;exact R13_5'.
 - rewrite G6 by discriminate;rewrite SP5;unfold FinishEntry.saved;ring.
 - intros j sg k J K;rewrite BU by (unfold PrepareCopies.dest;destruct sg;lia);exact (Staged0 j sg k J K).
 - apply rows_geometry;intros j J.
   destruct (T1 j J) as ((_ & Sq & _) & Y & L & Vt).
   exists (FinishNative.slot pk s1 1 j),(FinishNative.power_row F s1 j);split;[exact Y|split;[exact L|split;[exact Sq|split;[exact Vt|]]]].
   cbv zeta;intros i I;destruct (Out2 j J) as [_ Rows];cbv zeta in Rows;rewrite (SgK j J) in Rows.
   rewrite !coord_slot,!SK by lia;exact (Rows i I).
 - apply rows_geometry;intros j J.
   destruct (T3 j J) as ((_ & Sq & _) & Y & L & Vt).
   exists (FinishNative.slot ps s3 1 j),(FinishNative.power_row (F+320) s3 j);split;[exact Y|split;[exact L|split;[exact Sq|split;[exact Vt|]]]].
   cbv zeta;intros i I;destruct (Out4 j J) as [_ Rows];cbv zeta in Rows;rewrite (SgS j J) in Rows.
   rewrite !coord_slot,!SS by lia;exact (Rows i I).
 - intros x X;unfold EligibleLanes.touched in X;rewrite BU by lia;apply Kept0;unfold FinishEntry.written;rewrite CT;lia.
Qed.
End Pair.
