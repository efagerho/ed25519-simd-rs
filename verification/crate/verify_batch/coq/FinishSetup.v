(* The setup side of the decoder segment as one checked core run: from the
   return of the signature-scalar check with a live mask, through the copy
   loop, the decoder prologue, both setups and pow2, to the decoder's CALL of
   the key's finish ([FinishEntry.entry]). *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Memory Program Images.
From Machine.core.theory Require Permissions ByteRanges.
From Machine Require sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Curve25519 Require Import Radix51 Radix51Digits DecompressionRadix51.
From Curve25519.group Require Decompression.
From Ed25519Simd.Decode Require Decode NativeProduct FieldLiterals DecoderBytes HelperBytes ProductAccess Unpack PowAddress.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.Pow2 Require ObjectBytes.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require Return Rows LoadedImage BatchWindow BatchScalar ScalarInputs ScalarReturn PrepareCopies
 BatchDecode DecoderFrame KeySquare DecoderPower PowerReturn EncodingAccess DecoderInputAccess DecoderSquareAccess
 DecoderSetupAccess Digest FinishEntry SetupNative PairSetupNative CopyNative.
Import ListNotations. Local Open Scope Z_scope.
Local Notation kernel:=NativeProduct.kernel.

(* Field values read the five limbs only. *)
Lemma u_ext h h' : (forall i,h i=h' i) -> forall i,u_digits h i=u_digits h' i.
Proof. intros E i;unfold u_digits,finite,DeferredCarry.carry,scaled_digit;rewrite !E;reflexivity. Qed.
Lemma v_ext h h' : (forall i,h i=h' i) -> forall i,v_digits h i=v_digits h' i.
Proof.
 intros E i;unfold v_digits,finite,DeferredCarry.carry,biased_digit;rewrite !E,!(u_ext h h' E);reflexivity.
Qed.
Lemma yy_ext y y' : (forall i,(i<5)%nat -> y i=y' i) -> forall i,Decode.yy kernel y i=Decode.yy kernel y' i.
Proof. intro E;apply SetupNative.mul_ext;assumption. Qed.
Lemma uv_ext y y' : (forall i,(i<5)%nat -> y i=y' i) -> forall i,Decode.uv kernel y i=Decode.uv kernel y' i.
Proof.
 intros E i;rewrite !SetupNative.uv_mul;apply SetupNative.mul_ext;intros k K.
 - apply u_ext,yy_ext,E.
 - apply v_ext,yy_ext,E.
Qed.

Section Pair.
Context {iteration:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias pc:Z) (text:list Z) (e:State.state).
Hypotheses (adm:caller_conditions pol bias pc text e) (live:(0<Scatter.count e)%nat)
 (aligned:(bias+DecoderFrame.origin) mod 64=0) (rows:(0<BatchWindow.remaining e)%nat).
Local Notation policy:=(Return.store_policy e).
Local Notation stack:=(FinishEntry.saved pol e).
Local Notation T:=(FinishEntry.frame pol e).

Local Lemma P : Return.placement e.
Proof. exact (proj1 (batch_inputs _ _ _ _ _ adm live)). Qed.
Local Lemma I : LoadedImage.loaded pol bias (byte e) (Return.writable e).
Proof. exact (callee_image _ _ _ _ _ adm live). Qed.
Local Lemma depth : Return.sp e-1120=stack /\ Rows.frame e=Return.sp e-1000.
Proof. unfold FinishEntry.saved,BatchScalar.common_top,Rows.frame,Return.sp;destruct pol;split;ring. Qed.
Local Lemma bounds : 0<=Return.sp e-16384 /\ Return.sp e+9<=2^64 /\ 0<=Return.scratch e /\ Return.scratch e+25344<=2^64 /\
 (Return.scratch e+25344<=Return.sp e-16384 \/ Return.sp e+8<=Return.scratch e) /\ Return.scratch e mod 64=0.
Proof.
 pose proof P as B;destruct (Return.stack_ok _ B) as [[L H] _];destruct (Return.scratch_ok _ B) as [[SL SH] A];pose proof (Return.scratch_stack _ B) as D.
 unfold ByteRanges.disjoint in D;lia.
Qed.
Local Lemma writes x : Return.writable e x <-> State.writable policy x=true.
Proof. symmetry;apply Return.store_policy_spec. Qed.
Local Lemma inputs : BatchDecode.readable e.
Proof.
 destruct (batch_inputs _ _ _ _ _ adm live) as [_ [[_ Slices] _]].
 intros j sig J;destruct (Slices _ (BatchWindow.live_row e j rows)) as [Key [Sig _]].
 unfold ScalarInputs.encoding_ptr;destruct sig;[|exact Key].
 destruct Sig as [[L H] Away];split;[unfold MemoryGeometry.fits64;lia|intros x X;apply Away;lia].
Qed.

(* The linked symbols of the segment are unchanged at the scalar return. *)
Local Lemma symbol c a bs : ScalarReturn.scalar_return pol bias e c -> In (a,bs) (LoadedImage.children pol) ->
 loaded c (bias+a) bs /\ 0<=bias+a /\ bias+a+Z.of_nat(length bs)<=2^64.
Proof.
 intros R In;destruct (LoadedImage.symbols _ _ _ _ I _ _ In) as [[L H] Map].
 split;[|lia];intros k K;rewrite (ScalarReturn.original _ _ _ _ R);[apply Map,K|].
 apply (LoadedImage.immutable _ _ _ _ I);left;exists a,bs;split;[exact In|unfold LoadedImage.extent;lia].
Qed.
Local Lemma symbol_ro a bs : In (a,bs) (LoadedImage.children pol) ->
 forall k,(k<length bs)%nat -> State.writable policy (bias+a+Z.of_nat k)=false.
Proof.
 intros In k K;apply not_true_iff_false;rewrite <-writes.
 apply (LoadedImage.immutable _ _ _ _ I);left;exists a,bs;split;[exact In|unfold LoadedImage.extent;lia].
Qed.
Local Lemma decoder_in : In (DecoderBytes.address,DecoderBytes.symbol_bytes) (LoadedImage.children pol).
Proof. apply in_or_app;left;do 5 right;left;reflexivity. Qed.
Local Lemma power_in : In (PowAddress.address,Ed25519Simd.Pow2.ObjectBytes.symbol_bytes) (LoadedImage.children pol).
Proof. apply in_or_app;left;do 6 right;left;reflexivity. Qed.
Local Lemma helper_in : In (HelperBytes.address,HelperBytes.symbol_bytes) (LoadedImage.children pol).
Proof. apply in_or_app;left;do 7 right;left;reflexivity. Qed.
Local Lemma common_in : In (CommonBytes.address,CommonBytes.symbol_bytes) (LoadedImage.children pol).
Proof. apply in_or_app;left;left;reflexivity. Qed.
Local Lemma linked_children a bs : In (a,bs) PairSetupNative.linked -> In (a,bs) (LoadedImage.children pol).
Proof.
 intros [E|[E|[E|[]]]];injection E as <- <-;[exact decoder_in|exact helper_in|exact power_in].
Qed.
Local Lemma linked_ro : readonly bias PairSetupNative.linked policy.
Proof. intros a bs In;apply symbol_ro,linked_children,In. Qed.
Local Lemma linked_ok c : ScalarReturn.scalar_return pol bias e c -> images_ok bias PairSetupNative.linked c.
Proof. intros R a bs In;apply (symbol c a bs R),linked_children,In. Qed.

(* The encodings read from the staged copies are the original ones. *)
Local Lemma original sig j : (j<8)%nat ->
 read_le 32 (byte e) (ScalarInputs.encoding_ptr e j sig)=BatchDecode.original_encoding sig e j.
Proof.
 intro J;unfold BatchDecode.original_encoding;rewrite <-Digest.read_octets by exact (Return.byte_bound e).
 destruct sig;reflexivity.
Qed.

Local Tactic Notation "member" int(n) :=
 apply SetupNative.covers_member;cbn [DecoderSetupAccess.pair_phases];do n right;left;reflexivity.
Theorem to_finish c : ScalarReturn.scalar_return pol bias e c -> State.reg c State.RAX<>0 ->
 exists n s,Machine.core.Access.run (FinishEntry.setup_permissions pol bias e) policy n c=Some s /\
 FinishEntry.entry pol bias e c s.
Proof.
 intros R AX0.
 destruct depth as [Stack Frame];destruct bounds as (SL & SH & XL & XH & XS & XA).
 pose proof inputs as Inputs.
 assert (Writable:forall x,(Return.sp e-16384<=x<Return.sp e \/ Return.scratch e<=x<Return.scratch e+25344) ->
   State.writable policy x=true) by (intros x X;apply writes;unfold Return.writable,Return.span;lia).
 destruct (symbol c _ _ R common_in) as [MapC FitC].
 (* common+65 .. CALL *)
 destruct (CopyNative.copy bias (stack+8) (Return.scratch e) (Rows.frame e+512) (ScalarInputs.encoding_ptr e) policy
   ltac:(lia) (symbol_ro _ _ common_in) ltac:(lia) ltac:(rewrite (Znumtheory.Zmod_div_mod 32 64) by (lia || exists 2;reflexivity);rewrite XA;reflexivity)
   ltac:(lia) ltac:(intros j sig J;destruct (Inputs j sig J) as [[L H] _];lia) ltac:(lia)
   ltac:(intros x X;apply Writable;lia) ltac:(intros x X;apply Writable;lia)
   ltac:(intros j sig x J X;apply not_true_iff_false;rewrite <-writes;exact (proj2 (Inputs j sig J) x X))
   ltac:(lia) ltac:(lia) c MapC
   ltac:(rewrite (ScalarReturn.return_pc _ _ _ _ R);f_equal;ring)
   ltac:(rewrite (ScalarReturn.return_stack _ _ _ _ R);unfold FinishEntry.saved;ring)
   (ScalarReturn.scratch_base _ _ _ _ R) (ScalarReturn.pointer_table _ _ _ _ R)
   ltac:(pose proof (ScalarReturn.scalar_mask _ _ _ _ R);lia) (ScalarReturn.pointers _ _ _ _ R))
   as (d & X1 & PC1 & SP1 & Ret1 & DI1 & SI1 & DX1 & R14_1 & R15_1 & G1 & Staged1 & B1).
 pose proof (linked_ok c R) as M0.
 pose proof (images_after _ _ _ _ _ _ linked_ro M0 (Permissions.run_erases _ _ _ _ _ X1)) as M1.
 assert (Base:Return.scratch e+1024+0=BatchDecode.point e false /\ Return.scratch e+1024+1280=BatchDecode.point e true)
   by (unfold BatchDecode.point,BatchDecode.point_offset;split;ring).
 destruct (PairSetupNative.to_finish bias stack (Return.scratch e+1024) (Return.scratch e) policy linked_ro aligned
   ltac:(rewrite Z.add_mod,XA by lia;reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros x X;apply Writable;lia)
   ltac:(lia) ltac:(intros x X;apply Writable;lia) ltac:(lia) ltac:(lia)
   (FinishEntry.setup_permissions pol bias e) (DecoderPower.locations pol bias e) d
   ltac:(member 2) ltac:(member 6)
   ltac:(intros [|];[member 7|member 3])
   ltac:(intros [|];cbv iota;[rewrite (proj2 Base);member 8|rewrite (proj1 Base);member 4])
   ltac:(intros [|];cbv iota;[rewrite (proj2 Base);member 9|rewrite (proj1 Base);member 5])
   ltac:(member 1)
   ltac:(cbv [DecoderPower.locations FlatMemory.origin DecoderPower.regions];ring)
   ltac:(cbv [DecoderPower.locations FlatMemory.origin DecoderPower.regions];ring)
   ltac:(cbv [DecoderPower.locations FlatMemory.origin DecoderPower.regions KeySquare.link_slot];
     unfold PairSetupNative.frame_top,DecoderFrame.top,FinishEntry.saved;ring)
   ltac:(cbv [DecoderPower.locations FlatMemory.origin DecoderPower.regions KeySquare.link_slot];
     unfold PairSetupNative.frame_top,DecoderFrame.top,FinishEntry.saved;ring)
   eq_refl M1 ltac:(rewrite PC1,Z.add_0_r;reflexivity) ltac:(rewrite SP1;ring) DI1 SI1 DX1)
   as (n & s & X2 & PC2 & SP2 & DI2 & SI2 & BX2 & N2 & BP2 & R15_2 & R9_2 & R13r & R14r & S8 & S16 & S24 & S32 & S40 & K2 & B2 & V2).
 pose proof (images_after _ _ _ _ _ _ linked_ro M1 (Permissions.run_erases _ _ _ _ _ X2)) as M2.
 (* the staged copies at the decoder entry are the original encodings *)
 assert (Copied:forall j (sig:bool) k,(j<8)%nat -> 0<=k<32 ->
   State.byte d (Return.scratch e+32*Z.of_nat j+(if sig then 256 else 0)+k)=byte e (ScalarInputs.encoding_ptr e j sig+k)).
 { intros j sig k J K;rewrite Staged1 by assumption;apply (ScalarReturn.original _ _ _ _ R),(proj2 (Inputs j sig J));lia. }
 assert (Enc:forall (sig:bool) j,(j<8)%nat ->
   Unpack.encoded (State.byte d) (Return.scratch e+(if sig then 256 else 0)) j=BatchDecode.original_encoding sig e j).
 { intros sig j J;rewrite <-original by exact J;unfold Unpack.encoded;apply Basics.read_le_ext;intros k K.
   rewrite <-Copied by (exact J || cbn in K;lia);f_equal;ring. }
 exists (88+n)%nat,s;split.
 { refine (Permissions.run_append _ _ _ _ _ _ _ (SetupNative.covered _ _ _ _ _ _ _ X1) X2).
   apply SetupNative.covers_member;left;reflexivity. }
 assert (Same:forall x,~(Return.scratch e+1024<=x<Return.scratch e+1024+2560) -> ~(T-1944<=x<stack) -> State.byte s x=State.byte d x)
   by exact B2.
 pose proof (Z.mod_pos_bound (stack-40) 64 ltac:(lia)) as MB.
 assert (TB:stack-743<=T<=stack-680) by (unfold FinishEntry.frame,DecoderFrame.top;lia).
 constructor.
 - intros a bs In;apply M2,in_or_app;now left.
 - exact PC2.
 - exact SP2.
 - split;[exact BX2|exact DI2].
 - exact SI2.
 - exact N2.
 - exact BP2.
 - exact R9_2.
 - intros sig j J;destruct (V2 sig j J) as [Bit _].
   rewrite Bit;unfold Unpack.sign;
   destruct (Unpack.unpack_correct (State.byte d) (Return.scratch e+(if sig then 256 else 0)) j (SetupNative.bytes_ok d) J) as (_ & _ & Sign).
   unfold Unpack.sign in Sign;rewrite Sign,Enc by exact J;reflexivity.
 - exact K2.
 - intros sig j J;destruct (V2 sig j J) as (_ & Split & Sq & Val & Slots).
   set (y':=Unpack.unpack (State.byte d) (Return.scratch e+(if sig then 256 else 0)) j) in *.
   assert (PT:0<=(if sig then 1280 else 0)<=1280) by (destruct sig;lia).
   assert (Pt:BatchDecode.point e sig=Return.scratch e+1024+(if sig then 1280 else 0))
     by (unfold BatchDecode.point,BatchDecode.point_offset;destruct sig;ring).
   assert (Y:forall i,(i<5)%nat -> FinishEntry.row s (BatchDecode.point e sig+320) j i=y' i).
   { intros i I;unfold FinishEntry.row;rewrite Pt;exact (proj1 (proj2 (Slots i I))). }
   cbv zeta.
   destruct (Unpack.unpack_correct (State.byte d) (Return.scratch e+(if sig then 256 else 0)) j (SetupNative.bytes_ok d) J) as (_ & Pack & _).
   fold y' in Pack.
   split;[intros i I;rewrite Y by exact I;apply Unpack.unpack_strict,I|].
   split;[rewrite (limbs_ext _ _ Y);change (pack y'=BatchDecode.original_encoding sig e j mod 2^255);rewrite Pack,Enc by exact J;reflexivity|].
   split;[exact Sq|].
   split.
   { transitivity (Decompression.power (Decode.value (Decode.uv kernel y')) Decompression.exponent);[exact Val|].
     apply (f_equal (fun z=>Decompression.power z Decompression.exponent)).
     unfold Decode.value,pack;apply (f_equal PrimeField.residue);apply limbs_ext;intros i I;symmetry;apply uv_ext,Y. }
   intros i I;destruct (Slots i I) as (U0 & _ & _ & U3);split.
   + transitivity (u_digits (Decode.yy kernel y') i);[|apply u_ext;intro k;apply yy_ext;intros m M;symmetry;apply Y,M].
     unfold FinishEntry.row;rewrite Pt;exact U0.
   + transitivity (Decode.uv kernel y' i);[|symmetry;apply uv_ext,Y].
     unfold FinishEntry.row;rewrite Pt;exact U3.
 - rewrite (SetupNative.load_same d s) by (intros x X;apply Same;lia).
   replace stack with (stack+8-8) by ring;rewrite Ret1;f_equal;ring.
 - rewrite S8,S16,S24,S32,S40,R14_1,!G1 by discriminate;repeat split.
 - intros j sig k J K;unfold PrepareCopies.dest.
   rewrite Same by (destruct sig;lia);apply Copied;assumption.
 - assert (CT:BatchScalar.common_top pol e=stack+112) by (unfold FinishEntry.saved;ring).
   intros x X;unfold FinishEntry.written in X;rewrite CT in X;rewrite Same by lia;apply B1;lia.
Qed.
End Pair.
