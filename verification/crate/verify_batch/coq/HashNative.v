(* From the batch wrapper's status test after preparation through the
   SHA-512 return: the masked lengths, the call, the callee's own contract
   under the caller's permissions, and what the digests mean for the
   original descriptors of the window. *)
From Coq Require Import List ZArith Bool Lia.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage Audit.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program Symbolic.
From Machine.core.theory Require Permissions ByteRanges.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.Sha512Challenge Require Audit Object CallFrame Returned Output Frame CoreSetup ObjectBytes LiteralBytes.
From Ed25519Simd.VerifyBatch Require WindowFacts DispatchNative DispatchAccess HashAccess HashLayout NativeHash Digest.
From Ed25519Simd.VerifyBatch Require PrepareCopies ScalarInputs WrapperInputs.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=Sha512Challenge.ObjectBytes.symbol_bytes.
Local Notation rom:=Sha512Challenge.LiteralBytes.symbol_bytes.

Lemma sha_image pol : In (DispatchNative.callee,code) (children pol).
Proof. apply in_or_app;left;do 3 right;left;reflexivity. Qed.
Lemma literal_image pol : In (Sha512Challenge.LiteralBytes.address,rom) (children pol).
Proof. apply in_or_app;left;do 4 right;left;reflexivity. Qed.

Section Hash.
Context {window:BatchWindow.t}.
Variables (pol:Equations.policy) (bias pc:Z) (text:list Z) (e:State.state).
Hypotheses (adm:caller_conditions pol bias pc text e) (remaining:(0<BatchWindow.remaining e)%nat)
 (code_text:DispatchNative.bound pc text) (size:(458<length text)%nat).
Local Notation f:=(Rows.frame e).
Local Notation o:=(bias+pc).
Local Notation policy:=(store_policy e).

Let live : (0<Scatter.count e)%nat.
Proof. pose proof (BatchWindow.total e remaining);lia. Qed.

(* The facts the wrapper state after preparation provides. *)
Record prepared (p:state) : Prop := Prepared {
 at_test : rip p=w64(o+385);
 status : reg p RAX=1;
 frame_ptr : reg p RSP=f;
 scratch_reg : reg p R15=scratch e;
 flags : forall j,(j<8)%nat -> let b:=byte p (f+832+Z.of_nat j) in (b=0 \/ b=1) /\ (b=1 <-> HashLayout.eligible pol e j);
 inputs : WrapperInputs.layout e (byte p);
 staged : PrepareCopies.staged (byte e) (byte p) (scratch e) (ScalarInputs.encoding_ptr e) 8;
 kept : WindowFacts.original e p
}.

Theorem hashed p : prepared p -> exists q n t,
 Machine.core.Access.run (DispatchAccess.hash_permissions o text f) policy 12 p=Some q /\
 Machine.core.Access.run (HashAccess.permissions bias e (fun _=>true)) policy n q=Some t /\
 rip t=o+458 /\ reg t RSP=f /\ (forall g,In g Sha512Challenge.Returned.saved -> reg t g=reg p g) /\
 (forall j,(j<8)%nat -> HashLayout.eligible pol e j ->
   Scalar.ScalarSpec.lane_input (ByteRanges.buffer_words (byte t) f) j=
   little_endian (SHA512.Spec.sha512 (r_bytes(HashLayout.row e j)++key_bytes(HashLayout.row e j)++message(HashLayout.row e j)))) /\
 (forall x,~(sp e-16384<=x<f+512) -> ~(f+704<=x<f+768) -> byte t x=byte p x) /\
 WindowFacts.original e t.
Proof.
 intros [PC AX SP R15 Flags Layout Staged Keep].
 destruct (batch_inputs _ _ _ _ _ adm live) as [Place [Borrow [_ [_ [_ Hash]]]]].
 pose proof (callee_image _ _ _ _ _ adm live) as Image.
 destruct (stack_ok _ Place) as [[SL SH] _];destruct (scratch_ok _ Place) as [[DL DH] DA].
 pose proof (WindowFacts.text_fit _ _ _ _ _ adm) as Fit.
 pose proof (WindowFacts.child_fit _ _ _ _ _ Image (sha_image pol)) as ShaFit.
 assert (Disp:exists q,Machine.core.Access.run (DispatchAccess.hash_permissions o text f) policy 12 p=Some q /\
   rip q=bias+DispatchNative.callee /\ reg q RSP=f-8 /\ load 8 q (f-8)=o+458 /\
   reg q RDI=f /\ reg q RSI=scratch e+256 /\ reg q RDX=scratch e /\ reg q RCX=f+640 /\ reg q R8=f+704 /\
   (forall g,g<>RSP -> g<>RDI -> g<>RSI -> g<>RDX -> g<>RCX -> g<>R8 -> reg q g=reg p g) /\
   (forall j,(j<8)%nat -> load 8 q (f+704+8*Z.of_nat j)=DispatchNative.masked_length p f j) /\
   (forall x,x<f-8 \/ f<=x<f+704 \/ f+768<=x -> byte q x=byte p x)).
 { destruct (DispatchNative.dispatched (DispatchAccess.hash_permissions o text f) policy bias pc f text code_text Fit size
     (WindowFacts.text_ro _ _ _ _ _ adm live)
     ltac:(intros j J;apply Permissions.within_spec;lia)
     ltac:(unfold Rows.frame,sp in *;lia) ltac:(assert (0<Z.of_nat(length code)) by (vm_compute;reflexivity);lia)
     ltac:(intros x X;cbn [DispatchAccess.hash_permissions G.readable];apply RegionAccess.byte_region with (base:=f+832) (size:=8);[now left|lia])
     ltac:(intros x X;cbn [DispatchAccess.hash_permissions G.readable];apply RegionAccess.byte_region with (base:=f+704) (size:=64);[now right;left|lia])
     ltac:(intros x X;apply store_policy_spec;left;unfold span,Rows.frame,sp in *;lia)
     ltac:(intros x X;apply store_policy_spec;left;unfold span,Rows.frame,sp in *;lia)
     p (WindowFacts.text_loaded _ _ _ _ _ _ adm live Keep) PC AX SP)
     as (q & Run & At & QSP & Link & DI & SI & DX & CX & R8 & Regs & Lens & Bytes).
   exists q;rewrite R15 in SI,DX;rewrite (w64_small (scratch e+256)) in SI by lia;auto 20. }
 destruct Disp as (q & Run & At & QSP & Link & DI & SI & DX & CX & R8 & Regs & Lens & Bytes).
 pose proof (WindowFacts.original_after _ _ _ _ _ Keep Run) as KeepQ.
 assert (Ptr:forall j,(j<8)%nat -> load 8 q (f+640+8*Z.of_nat j)=NativeHash.field e j 16).
 { intros j J;transitivity (ByteRanges.read_word (byte p) (WrapperInputs.address e false j));[|exact (WrapperInputs.message _ _ Layout false j J)].
   unfold WrapperInputs.address;change (if false then 704 else 640) with 640.
   change (load 8 q (f+640+8*Z.of_nat j)=load 8 p (f+640+8*Z.of_nat j)).
   apply load_ext;intros i I;cbn in I;rewrite Bytes by lia;reflexivity. }
 assert (Len:forall j,(j<8)%nat -> load 8 q (f+704+8*Z.of_nat j)=if byte p (f+832+Z.of_nat j)=?0 then 0 else NativeHash.field e j 24).
 { intros j J;rewrite Lens by exact J;unfold DispatchNative.masked_length;destruct (_=?0);[reflexivity|].
   transitivity (ByteRanges.read_word (byte p) (WrapperInputs.address e true j));[|exact (WrapperInputs.message _ _ Layout true j J)].
   unfold WrapperInputs.address;change (if true then 704 else 640) with 704;reflexivity. }
 assert (Place':CallFrame.placement q (bias+DispatchNative.callee) code (bias+Sha512Challenge.LiteralBytes.address)).
 { unfold CallFrame.placement;set (s:=q).
   assert (Top:Sha512Challenge.Frame.sp s=f-8) by exact QSP.
   assert (Out:Sha512Challenge.Frame.dst s=f) by exact DI.
   assert (Bounds:sp e-16384<=Sha512Challenge.Frame.frame s-8 /\ Sha512Challenge.Frame.frame s<=Sha512Challenge.Frame.sp s-8).
   { unfold Sha512Challenge.Frame.frame;rewrite Top;pose proof (Z.mod_pos_bound (f-8-8) 64 ltac:(lia));unfold Rows.frame,sp in *;lia. }
   assert (Source:forall a n,0<=n -> separate_input e a n -> Sha512Challenge.Frame.source s a n).
   { intros a n Size [Fits Away];split;[exact Fits|destruct (Z.eq_dec n 0) as [->|NZ];[now left|right]].
     split;apply ByteRanges.disjoint_of_exclusion;try lia;intros x InSource Overlap;
       apply (Away x InSource);left;unfold span;rewrite ?Out in *;rewrite ?Top in *;unfold Rows.frame,sp in *;lia. }
   assert (Symbol:forall addr bs,In (addr,bs) (LoadedImage.children pol) -> Sha512Challenge.Frame.source s (bias+addr) (Z.of_nat(length bs))).
   { intros addr bs InText;apply Source;[lia|split].
     - exact (WindowFacts.child_fit _ _ _ _ _ Image InText).
     - exact (WindowFacts.child_fixed _ _ _ _ _ Image InText). }
   assert (Local:forall a n,0<=n -> MemoryGeometry.fits64 a n ->
     ByteRanges.disjoint f 512 a n -> ByteRanges.disjoint (Sha512Challenge.Frame.frame s-8)
       (Sha512Challenge.Frame.sp s-Sha512Challenge.Frame.frame s+8) a n -> Sha512Challenge.Frame.source s a n)
     by (intros;split;[assumption|right;now rewrite Out]).
   constructor.
   - unfold Rows.frame,sp in *;lia.
   - rewrite Out,Top;unfold MemoryGeometry.fits64,ByteRanges.disjoint,Rows.frame,sp in *;lia.
   - split;[apply (Symbol _ code (sha_image pol))|].
     split;[apply (Symbol _ rom (literal_image pol))|rewrite Z.add_mod,(load_alignment _ _ _ Hash) by lia;reflexivity].
   - unfold s.
     rewrite SI,DX,CX,R8;split;[|split;[|split]];apply Local;
       unfold MemoryGeometry.fits64,ByteRanges.disjoint in *;rewrite ?Top in *;
       unfold Rows.frame,sp in *;try lia.
     all: destruct (scratch_stack _ Place);unfold Rows.frame,sp in *;lia.
   - intros j J;change (Sha512Challenge.Output.message_length s j) with (load 8 q (reg q State.R8+8*Z.of_nat j)).
     unfold s.
     rewrite R8,CX,Len,Ptr by exact J.
     pose proof (BatchWindow.live_row e j remaining) as I.
     destruct (proj2 Borrow _ I) as [_ [_ Slice]].
     assert (Nonneg:0<=NativeHash.field e j 24).
     { unfold NativeHash.field;apply (proj1 (ByteRanges.read_word_bound _ _ (Return.byte_bound e))). }
     destruct (Z.eqb_spec (byte p (f+832+Z.of_nat j)) 0) as [Off|On].
     + split;[lia|split;[|now left]];destruct Slice as [[SF0 SF1] _];unfold NativeHash.field in *;split;lia.
     + split;[split;[exact Nonneg|]|apply Source;[exact Nonneg|exact Slice]].
       apply (sha_lengths _ _ _ Hash _ I);apply (proj1 (proj2 (Flags j J)));destruct (proj1 (Flags j J)) as [B|B];lia. }
 assert (QIP:rip q=w64(bias+DispatchNative.callee)) by (rewrite At;symmetry;apply w64_small;assert (0<Z.of_nat(length code)) by (vm_compute;reflexivity);lia).
 destruct (Sha512Challenge.Audit.core_return _ _ _ _ Sha512Challenge.Object.assembled_sha512_challenge_correct bias q Place'
   (WindowFacts.child_loaded _ _ _ _ _ _ Image KeepQ (sha_image pol))
   (WindowFacts.child_loaded _ _ _ _ _ _ Image KeepQ (literal_image pol)) QIP) as (n & t & Checked & Digest).
 pose proof (Z.mod_pos_bound (f-16) 64 ltac:(lia)) as Pad.
 assert (Stack:Sha512Challenge.CoreSetup.stack q=f-16-(f-16) mod 64-704)
   by (unfold Sha512Challenge.CoreSetup.stack,Sha512Challenge.CoreSetup.bp;rewrite QSP;replace (f-8-8) with (f-16) by lia;reflexivity).
 assert (Sub:forall x,State.writable (Sha512Challenge.CallFrame.policy q) x=true -> Return.writable e x).
 { intros x X;apply Sha512Challenge.CallFrame.writable_at in X;left.
   change (Sha512Challenge.CoreSetup.stack q-8<=x<reg q RSP \/ reg q RDI<=x<reg q RDI+512) in X.
   rewrite Stack,QSP,DI in X;unfold span,Rows.frame,sp in *;lia. }
 assert (Wide:Machine.core.Access.run (HashAccess.permissions bias e (fun _=>true)) policy n q=Some t).
 { eapply Permissions.run_weaken;[| | |exact Checked].
   - intros x X;apply store_policy_spec,Sub,X.
   - intros x X;exact X.
   - intros x X;cbv [Sha512Challenge.CallFrame.permissions Sha512Challenge.RowDispatch.permissions G.readable] in X.
     unfold Sha512Challenge.CallFrame.readable in X;apply existsb_exists in X as ([a m] & Member & Hit).
     cbn [HashAccess.permissions G.readable];unfold RegionAccess.in_regions,HashAccess.ranges.
     apply existsb_exists;apply in_app_or in Member as [Member|Member].
     + unfold Sha512Challenge.CallFrame.regions in Member;rewrite SI,DX,CX,R8,QSP,Stack in Member.
       exists (a,m);split;[|exact Hit];apply in_or_app;left.
       destruct Member as [E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
         [left|right;left|right;right;left|do 3 right;left|do 4 right;left|do 5 right;left];
         reflexivity || (f_equal;lia).
     + apply in_map_iff in Member as (j & E & J);apply in_seq in J;injection E as <- <-.
       exists (NativeHash.field e j 16,NativeHash.field e j 24);split.
       * apply in_or_app;right;apply in_map_iff;exists j;split;[reflexivity|apply in_seq;lia].
       * assert (Hit':Permissions.within (load 8 q (reg q RCX+8*Z.of_nat j)) (load 8 q (reg q State.R8+8*Z.of_nat j)) x=true) by exact Hit.
         rewrite CX,R8,Ptr,Len in Hit' by lia;apply Permissions.within_spec in Hit';apply Permissions.within_spec.
         destruct (_=?0) in Hit';[lia|lia]. }
 assert (Borrowed:forall j k,(j<8)%nat -> 0<=k<NativeHash.field e j 24 -> byte q (NativeHash.field e j 16+k)=byte e (NativeHash.field e j 16+k)).
 { intros j k J K;apply KeepQ;destruct (proj2 Borrow _ (BatchWindow.live_row e j remaining)) as [_ [_ [_ Away]]].
   apply Away;unfold NativeHash.field in *;lia. }
 assert (Encoded:forall j k (sig:bool),(j<8)%nat -> 0<=k<32 ->
   byte q ((if sig then scratch e+256 else scratch e)+32*Z.of_nat j+k)=byte e (ScalarInputs.encoding_ptr e j sig+k)).
 { intros j k sig J K;rewrite Bytes by (destruct (scratch_stack _ Place);destruct sig;unfold Rows.frame,sp in *;lia).
   rewrite <-(Staged j sig k J K);unfold PrepareCopies.dest;f_equal;destruct sig;ring. }
 assert (Input:forall j,(j<8)%nat -> HashLayout.eligible pol e j ->
   Sha512Challenge.Output.challenge_input q j=(r_bytes(HashLayout.row e j)++key_bytes(HashLayout.row e j)++message(HashLayout.row e j))%list).
 { intros j J On;unfold Sha512Challenge.Output.challenge_input,Sha512Challenge.Output.message_length.
   rewrite SI,DX,CX,R8,Ptr,Len by exact J.
   rewrite (proj2 (Z.eqb_neq _ 0)) by (pose proof (proj2 (proj2 (Flags j J)) On);lia).
   unfold HashLayout.row,read_input;cbn [r_bytes key_bytes message].
   unfold Sha512Challenge.Output.input_bytes;fold (Policy.octets (byte q) (scratch e+256+32*Z.of_nat j) 32).
   fold (Policy.octets (byte q) (scratch e+32*Z.of_nat j) 32).
   fold (Policy.octets (byte q) (NativeHash.field e j 16) (Z.to_nat (NativeHash.field e j 24))).
   f_equal;[|f_equal];apply Policy.octets_ext;intros k K.
   - exact (Encoded j k true J K).
   - exact (Encoded j k false J K).
   - apply Borrowed;[exact J|].
     assert (NN:0<=NativeHash.field e j 24) by
       (unfold NativeHash.field;apply (proj1 (ByteRanges.read_word_bound _ _ (Return.byte_bound e)))).
     rewrite Z2Nat.id in K by exact NN;exact K. }
 destruct Digest as [Back TSP Saved Digests].
 exists q,n,t;split;[exact Run|split;[exact Wide|]].
 split;[rewrite Back,QSP;exact Link|split;[rewrite TSP,QSP;ring|split]].
 { intros g G;rewrite Saved by exact G;apply Regs;destruct G as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate. }
 split.
 { intros j J On;pose proof (VerifyBatch.Digest.sha_to_scalar q (byte t) j J Digests) as Scalar.
   rewrite DI,(Input j J On) in Scalar;exact Scalar. }
 split;[|exact (WindowFacts.original_after _ _ _ _ _ KeepQ Wide)].
 intros x X Y;rewrite (Symbolic.run_outside _ _ _ _ _ Checked);[apply Bytes;unfold Rows.frame,Return.sp in *;lia|].
 apply Bool.not_true_is_false;intro W;apply Sha512Challenge.CallFrame.writable_at in W.
 change (Sha512Challenge.CoreSetup.stack q-8<=x<reg q RSP \/ reg q RDI<=x<reg q RDI+512) in W.
 rewrite Stack,QSP,DI in W;unfold Rows.frame,sp in *;lia.
Qed.
End Hash.
