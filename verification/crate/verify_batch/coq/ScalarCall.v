(* The scalar call of one window on the core machine: from the entry of
   preparation, with the staged frame, through the signature-scalar routine
   to its return address. The routine's mask and digits are stated for the
   original signatures of the window. *)
From Coq Require Import List Bool ZArith Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions ByteRanges.
From Machine Require sym.regions.MemoryGeometry.
From Curve25519 Require Import Scalar.
From Ed25519Simd.PrepareChunk Require CommonBytes Object ScalarEntry Staging.
From Ed25519Simd.SignatureScalar Require ObjectBytes OrderBytes.
From Ed25519Simd.VerifyBatch Require Import Policy.
From Ed25519Simd.VerifyBatch Require Return Rows Image LoadedImage BatchWindow ChunkRows IndexStores CallerSpills
 WrapperInputs ScalarReject ScalarInputs BatchScalar ScalarAccess ChunkStaging ScalarReturn Digest.
Local Open Scope Z_scope.
Local Notation writable:=Return.writable.
Local Notation store_policy:=Return.store_policy.
Local Notation scratch:=Return.scratch.
Local Notation output:=Return.output.

Ltac perms := unfold ScalarAccess.permissions,Permissions.join,ScalarAccess.glue,ScalarAccess.callee;
 cbn [G.executable G.readable].

Section Window.
Context {window:BatchWindow.t}.
Variables (pol:Equations.policy) (bias pc:Z) (e:State.state).
Hypotheses (site:LoadedImage.environment pol bias e) (live:(0<BatchWindow.remaining e)%nat)
 (slices:ScalarInputs.borrowed e) (rows:ChunkRows.readable e).
Local Notation f:=(Rows.frame e).
Local Notation perm:=(ScalarAccess.permissions pol bias e).
Local Notation pol':=(store_policy e).

(* The frame preparation leaves for the decoder and for the rejection path:
   the five fields of [EligibilityFrame.context], the saved spills and RBP. *)
Record frame (u:state) : Prop := Frame {
 links : BatchScalar.return_slots pol bias (bias+pc) e (byte u);
 outputs : BatchScalar.saved_outputs pol e (byte u);
 metadata : BatchWindow.metadata e (byte u);
 spills : CallerSpills.saved e (byte u);
 frame_pointer : reg u RBP=reg e RBP;
 inputs : WrapperInputs.layout e (byte u)
}.

Theorem through_window t :
 ChunkStaging.staged (bias+pc) (CommonBytes.address-pc) e BatchWindow.first (BatchWindow.remaining e) t ->
 exists k u,G.run perm pol' k t=Some u /\ ScalarReturn.scalar_return pol bias e u /\ frame u /\
 forall x,~(f-120<=x<f-8) -> ~(scratch e+512<=x<scratch e+1024) -> byte u x=byte t x.
Proof.
 intros [PC SP Ret Matrix Meta [SI [CX [DI DX]]] [R15 [R13 R14]] BP Left Next Spills Tables Kept].
 pose proof (LoadedImage.site_placement site) as P;pose proof P as B.
 destruct (Return.stack_ok _ B) as [[Lo Hi] _];destruct (Return.scratch_ok _ B) as [[SLo SHi] _].
 pose proof (Return.scratch_stack _ B) as SS.
 pose proof (Return.byte_bound e) as Bytes.
 pose proof (LoadedImage.site_image site) as I.
 assert (Code:forall a bs,In (a,bs) (LoadedImage.children pol) ->
   (0<=bias+a /\ bias+a+Z.of_nat(length bs)<=2^64) /\ loaded t (bias+a) bs /\
   forall x,bias+a<=x<bias+a+Z.of_nat(length bs) -> ~writable e x).
 { intros a bs C;destruct (LoadedImage.symbols _ _ _ _ I _ _ C) as [Fit Map].
   assert (RO:forall x,bias+a<=x<bias+a+Z.of_nat(length bs) -> ~writable e x).
   { intros x X;apply (LoadedImage.immutable _ _ _ _ I);left;exists a,bs;split;[exact C|exact X]. }
   split;[exact Fit|split;[intros i Ii;unfold loaded;rewrite Kept by (apply RO;lia);apply Map,Ii|exact RO]]. }
 assert (RO:forall a n,(forall x,a<=x<a+n -> ~writable e x) -> forall j,(Z.of_nat j<n) ->
   State.writable pol' (a+Z.of_nat j)=false).
 { intros a n Away j J;apply not_true_is_false;intro W;apply (Away (a+Z.of_nat j));[lia|apply Return.store_policy_spec,W]. }
 destruct (Code _ _ (BatchScalar.in_common pol)) as (CFit & CMap & CRO).
 destruct (Code _ _ (ScalarInputs.scalar_in pol)) as (SFit & SMap & SRO).
 destruct (Code _ _ (ScalarInputs.order_in pol)) as (OFit & OMap & ORO).
 unfold ScalarInputs.code,PrepareNative.scalar,PrepareNative.common in *.
 assert (Ptr:forall j,(j<8)%nat -> ScalarEntry.pointer (f+512) t j=ScalarReject.sig_ptr e (BatchWindow.row e j)+32).
 { intros j J;unfold ScalarEntry.pointer;replace (f+512+64+8*Z.of_nat j) with (f+576+8*Z.of_nat j) by ring.
   rewrite (proj1 (proj2 (Matrix j J)));reflexivity. }
 assert (Sig:forall j,(j<8)%nat -> 0<=ScalarReject.sig_ptr e (BatchWindow.row e j) /\
   ScalarReject.sig_ptr e (BatchWindow.row e j)+64<=2^64 /\
   forall x,ScalarReject.sig_ptr e (BatchWindow.row e j)<=x<ScalarReject.sig_ptr e (BatchWindow.row e j)+64 -> ~writable e x).
 { intros j J;destruct (slices _ (BatchWindow.live_row e j live)) as [[L H] Away];auto. }
 assert (Stack:forall x,Return.sp e-16384<=x<Return.sp e -> writable e x) by (intros x X;left;unfold Return.span;lia).
 assert (Away:forall j,(j<8)%nat -> ScalarReject.sig_ptr e (BatchWindow.row e j)+64<=Return.sp e-16384 \/
   Return.sp e<=ScalarReject.sig_ptr e (BatchWindow.row e j)).
 { intros j J;destruct (Sig j J) as (L & H & N);set (a:=ScalarReject.sig_ptr e (BatchWindow.row e j)) in *.
   destruct (Z_le_dec (a+64) (Return.sp e-16384));[left;lia|];destruct (Z_le_dec (Return.sp e) a);[right;lia|].
   exfalso;apply (N (Z.max a (Return.sp e-16384)));[lia|apply Stack;lia]. }
 assert (AwayS:forall j,(j<8)%nat -> ScalarReject.sig_ptr e (BatchWindow.row e j)+64<=scratch e \/
   scratch e+25344<=ScalarReject.sig_ptr e (BatchWindow.row e j)).
 { intros j J;destruct (Sig j J) as (L & H & N);set (a:=ScalarReject.sig_ptr e (BatchWindow.row e j)) in *.
   destruct (Z_le_dec (a+64) (scratch e));[left;lia|];destruct (Z_le_dec (scratch e+25344) a);[right;lia|].
   exfalso;apply (N (Z.max a (scratch e)));[lia|right;left;unfold Return.span;lia]. }
 assert (Apart:forall a n,0<n -> (forall x,a<=x<a+n -> ~writable e x) -> scratch e+1024<=a \/ a+n<=scratch e+512).
 { intros a n N R;destruct (Z_le_dec (scratch e+1024) a);[left;lia|];destruct (Z_le_dec (a+n) (scratch e+512));[right;lia|].
   exfalso;apply (R (Z.max a (scratch e+512)));[lia|];right;left;unfold Return.span;lia. }
 destruct (ScalarEntry.returns perm pol' CommonBytes.symbol_bytes (Staging.scalar_rel CommonBytes.address)
   (bias+CommonBytes.address) bias (f-8) (scratch e) (f+512) t
   PrepareChunk.Object.glue_at (Staging.scalar_target bias CommonBytes.address)
   CMap SMap OMap CFit SFit ltac:(change (Z.of_nat (length OrderBytes.symbol_bytes)) with 32 in OFit;exact OFit)
   ltac:(intros j J;apply (RO _ _ CRO);lia) ltac:(intros j J;apply (RO _ _ SRO);lia)
   ltac:(intros j J;apply (RO _ _ ORO);lia)
   ltac:(intros j J;perms;apply orb_true_iff;left;apply (BlockAccess.image_member _ _ CommonBytes.address CommonBytes.symbol_bytes);[destruct pol;left;reflexivity|lia])
   ltac:(intros x X;perms;apply orb_true_iff;right;apply Permissions.within_spec;unfold BatchScalar.scalar_size,BatchScalar.scalar_code;exact X)
   ltac:(intros x X;perms;apply orb_true_iff;left;apply Permissions.within_spec;lia)
   ltac:(intros x X;perms;apply orb_true_iff;right;rewrite !orb_true_iff;
         unfold BatchScalar.common_top in *;destruct pol;
         destruct (Z_lt_dec x (f-8-104));[right;apply Permissions.within_spec;lia|left;left;left;apply Permissions.within_spec;lia])
   ltac:(intros x X;perms;apply orb_true_iff;right;rewrite !orb_true_iff;
         left;right;apply Permissions.within_spec;exact X)
   ltac:(intros j x J X;perms;apply orb_true_iff;right;rewrite !orb_true_iff;
         left;left;right;apply existsb_exists;exists j;split;[apply in_seq;lia|];rewrite Ptr in X by exact J;
         apply Permissions.within_spec;exact X)
   ltac:(intros x X;apply Return.store_policy_spec;left;unfold Return.span,Rows.frame,Return.sp in *;lia)
   ltac:(intros x X;apply Return.store_policy_spec;right;left;unfold Return.span in *;lia)
   ltac:(rewrite PC;f_equal;ring) SP DI SI
   ltac:(unfold Rows.frame,Return.sp in *;lia) ltac:(unfold Rows.frame,Return.sp in *;lia) ltac:(lia)
   ltac:(lia)
   ltac:(intros j J;rewrite Ptr by exact J;destruct (Sig j J) as (L & H & _);lia)
   ltac:(intros j J;rewrite Ptr by exact J;destruct (Away j J);destruct (AwayS j J);unfold Rows.frame,Return.sp in *;lia)
   ltac:(split;[unfold ByteRanges.disjoint,Rows.frame,Return.sp in *;lia|split;
           [apply (Apart _ (Z.of_nat (length SignatureScalar.ObjectBytes.symbol_bytes)) ltac:(vm_compute;reflexivity) SRO)|apply (Apart _ 32 ltac:(lia) ORO)]]))
   as (k & u & Run & [UPC USP _ _ UBX U15 U12 U13 U14 UBP [P8 [P16 [P24 [P32 P40]]]] UBytes [Mask Digits]]).
 exists k,u;split;[exact Run|].
 assert (Same:forall x,~(f-120<=x<f-8) -> ~(scratch e+512<=x<scratch e+1024) -> byte u x=byte t x).
 { intros x X Y;apply UBytes;[replace (f-8-112) with (f-120) by ring;lia|lia]. }
 assert (Frame:forall x,f-8<=x<f+1008 -> byte u x=byte t x).
 { intros x X;apply Same;[lia|unfold Rows.frame,Return.sp in *;unfold ByteRanges.disjoint in SS;lia]. }
 assert (Word:forall a,f-8<=a -> a+8<=f+1008 -> load 8 u a=load 8 t a) by (intros a A1 A2;apply load_ext;intros i Ii;apply Frame;lia).
 assert (Scal:forall j,(j<8)%nat -> load 32 t (ScalarEntry.pointer (f+512) t j)=ScalarReject.original_scalar e (BatchWindow.row e j)).
 { intros j J;rewrite Ptr by exact J;unfold ScalarReject.original_scalar,read_input;cbn [s_bytes].
   rewrite Digest.read_octets by exact Bytes;fold (ScalarReject.sig_ptr e (BatchWindow.row e j)).
   apply read_le_ext;intros i Ii;apply Kept;destruct (Sig j J) as (_ & _ & N);apply N;lia. }
 assert (Left':Z.of_nat(BatchWindow.remaining e-8)=BatchWindow.next_count e).
 { symmetry;apply BatchWindow.live_count. }
 split;[constructor|split;[constructor|exact Same]].
 - rewrite UPC;reflexivity.
 - rewrite USP;unfold BatchScalar.common_top;destruct pol;ring.
 - exact Mask.
 - intros j J;rewrite <-Scal by exact J;apply (proj1 (Digits j J)).
 - intros j J;cbv zeta;rewrite <-Scal by exact J;apply (proj2 (Digits j J)).
 - exact UBX.
 - exact U15.
 - rewrite U13;exact CX.
 - rewrite U12;exact DX.
 - intros j sig J;destruct (Matrix j J) as (M0 & M8 & _).
   destruct sig;[rewrite Word by lia;replace (f+512+64+8*Z.of_nat j) with (f+576+8*Z.of_nat j) by ring;exact M8
                |rewrite Word by lia;replace (f+512+0+8*Z.of_nat j) with (f+512+8*Z.of_nat j) by ring;exact M0].
 - intros x X;rewrite (run_outside _ _ _ _ _ Run x);[apply Kept,X|].
   apply not_true_is_false;intro W;apply X,Return.store_policy_spec,W.
 - unfold BatchScalar.return_slots,BatchScalar.caller_word;change (ByteRanges.read_word (byte u)) with (load 8 u).
   rewrite Word by lia;exact Ret.
 - unfold BatchScalar.saved_outputs,BatchScalar.common_top;destruct pol;change (ByteRanges.read_word (byte u)) with (load 8 u).
   replace (f-8-0-24) with (f-8-24) by ring;replace (f-8-0-32) with (f-8-32) by ring;replace (f-8-0-16) with (f-8-16) by ring;
   replace (f-8-0-40) with (f-8-40) by ring;replace (f-8-0-8) with (f-8-8) by ring.
   rewrite P24,P32,P16,P40,P8,R13,R14,Left,R15,Left'.
   repeat split;intro More;rewrite (Next More);unfold ChunkRows.base;rewrite w64_small;[rewrite Nat2Z.inj_add;ring|].
   destruct rows as [[L H] _];pose proof (BatchWindow.total e live);rewrite BatchWindow.rest in More;lia.
 - apply IndexStores.metadata_preserved with (m:=byte t);[intros x X;apply Frame;lia|exact Meta].
 - intros x X;rewrite Frame by (unfold Rows.frame,Return.sp in *;lia);apply Spills,X.
 - rewrite UBP;exact BP.
 - destruct Tables as [T8 T9];constructor;[split|].
   + change (ByteRanges.read_word (byte u)) with (load 8 u);rewrite Word by lia;exact T8.
   + change (ByteRanges.read_word (byte u)) with (load 8 u);rewrite Word by lia;exact T9.
   + intros kind j J;unfold WrapperInputs.address,WrapperInputs.field;change (ByteRanges.read_word (byte u)) with (load 8 u).
     destruct (Matrix j J) as (_ & _ & M16 & M24);destruct kind;rewrite Word by lia;[exact M24|exact M16].
Qed.
End Window.
