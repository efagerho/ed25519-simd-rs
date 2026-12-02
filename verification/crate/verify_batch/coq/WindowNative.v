(* One live ZIP-215 window on the core machine, from the CALL of the key
   table builder in the common preparation to the window decision: the
   builder, publication, SHA-512, the scorer and scatter, under the window's
   permission set. *)
From Coq Require Import List ZArith Bool Lia.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage Audit.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions ByteRanges SysV Images.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.PrepareChunk Require CommonBytes Caller.
From Ed25519Simd.KeyTable Require ObjectBytes NativeBuilder NativeTable IdentityAccess BuilderNative Frame.
From Ed25519Simd.VerifyBatch Require WindowFacts PublishNative HashNative ScoreArgsNative ScoreNative LadderNative ExitNative DispatchNative.
From Ed25519Simd.VerifyBatch Require TableEntry TableUnwind PublishAccess DispatchAccess HashAccess HashCallCore
 ScoreArgumentAccess ScorePublishCore ScoreBodyCore ScoreAccess ExitAccess LeaveAccess.
From Ed25519Simd.VerifyBatch Require BatchScalar EligibleLanes RootDecision DecodedRows BatchDecode PrepareCopies ScalarInputs
 WrapperInputs HashLayout ScalarReject ChunkContext Prologue CallerSpills IndexStores ScoredChunk PreparedTables.
Import ListNotations. Local Open Scope Z_scope.
Module D:=Ed25519Simd.Radix16.Audit.
Local Notation common:=CommonBytes.symbol_bytes.

Definition block off n : list instruction := match decode_block n [(0,common)] off with Some ops=>ops | None=>[] end.
Definition table_call := Eval vm_compute in block 161 4.
Lemma table_block : decode_block 4 [(0,common)] 161=Some table_call.
Proof. vm_compute;reflexivity. Qed.

(* The LEAs and CALL that enter the table builder. *)
Section TableCall.
Variables (perm:G.permissions) (pol:policy) (o top:Z).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length common)<=2^64)
 (ro:forall j,(j<length common)%nat -> writable pol (o+Z.of_nat j)=false)
 (fetch:forall j,(j<length common)%nat -> G.executable perm (o+Z.of_nat j)=true)
 (frame:200<=top /\ top<2^64) (slot:forall x,top-112<=x<top-104 -> writable pol x=true)
 (target:0<=o-6553+185<2^64).
Lemma entered c : loaded c o common -> rip c=w64(o+161) -> reg c RSP=top-104 -> 0<=reg c RBX /\ reg c RBX+3584<2^64 ->
 exists t,G.run perm pol 4 c=Some t /\ rip t=o-6553+185 /\ reg t RSP=top-112 /\ load 8 t (top-112)=o+185 /\
 reg t RDI=reg c RBX+1024 /\ reg t RSI=reg c RBX+3584 /\ reg t RDX=8 /\
 (forall g,g<>RSP -> g<>RDI -> g<>RSI -> g<>RDX -> reg t g=reg c g) /\
 (forall x,x<top-112 \/ top-104<=x -> byte t x=byte c x).
Proof using All.
 intros Map PC SP BX;assert (Len:Z.of_nat(length common)=290) by reflexivity.
 symbolic Map fit ro fetch table_block.
 all: try solve [intros g A B C D;sym_eval;reflexivity].
 all: try solve [intros x X;sym_eval;reflexivity].
Qed.
End TableCall.
Lemma builder_target : CommonBytes.address-6553+185=KeyTable.ObjectBytes.address.
Proof. reflexivity. Qed.
Lemma read_same m m' a : (forall k,0<=k<8 -> m (a+k)=m' (a+k)) -> ByteRanges.read_word m a=ByteRanges.read_word m' a.
Proof. intro Same;apply Basics.read_le_ext;intros k K;apply Same;change (0<=k<8) in K;lia. Qed.

(* The window end on the core state (the definitions of WindowRun). *)
Section End.
Context {window:BatchWindow.t}.
Definition final_frame e (m:Z->Z) (abi:Prop):=match BatchWindow.first with O=>abi | S _=>abi /\ BatchWindow.saved e m end.
Definition returned e (t:State.state):=State.rip t=Bits.w64(State.load 8 e (Return.sp e)) /\
 State.reg t State.RSP=Return.sp e+8 /\ forall g,In g SysV.callee_saved -> State.reg t g=State.reg e g.
Definition next entry e (t:State.state):=State.rip t=Bits.w64(entry+VerifyBatch.Image.offset VerifyBatch.Image.Choose) /\
 State.reg t State.RSP=Rows.frame e /\ State.reg t State.R12=Z.of_nat(BatchWindow.remaining e-8) /\
 BatchWindow.saved_caller e t /\ ChunkContext.bindings e t.
Definition ended (values:(Z->Z)->Prop) entry e (t:State.state):=
 (forall x,~Return.writable e x -> State.byte t x=byte e x) /\ State.reg t State.RAX=1 /\ values (State.byte t) /\
 ((BatchWindow.remaining e<=8)%nat /\ final_frame e (State.byte t) (returned e t) \/
  (8<BatchWindow.remaining e)%nat /\ next entry e t).
End End.

(* The permissions of one live window (the bodies of ReadyCore's). *)
Section Permissions.
Context {window:BatchWindow.t}.
Variables (pol:Equations.policy) (bias pc:Z) (text:list Z) (e:State.state).
Definition table_permissions:=Permissions.join (BlockAccess.text_only (bias+TableEntry.site) PrepareChunk.CommonBytes.symbol_bytes)
 (IdentityAccess.permissions bias).
Definition dispatch_permissions:=match pol with
 | Equations.Zip215=>DispatchAccess.hash_permissions (bias+pc) text (Rows.frame e) end.
Definition permissions:=Permissions.join table_permissions
 (Permissions.join (KeyTable.NativeBuilder.permissions bias (TableEntry.frame pol e) (TableEntry.point e) (TableEntry.tables e))
 (Permissions.join (Permissions.join (PublishAccess.permissions bias (BatchScalar.common_top pol e)) dispatch_permissions)
   (@HashCallCore.publication_permissions window pol bias pc text e (fun _=>true)))).
End Permissions.

Local Ltac widen := eapply Permissions.run_weaken_permissions;[| |eassumption];intros ?x ?H;
 cbn [permissions table_permissions dispatch_permissions HashCallCore.publication_permissions
  ScorePublishCore.permissions ScoreBodyCore.permissions Permissions.join G.executable G.readable];
 rewrite ?orb_true_iff;tauto.

(* The window end, as WindowRun.finished states it on the core state. *)
Section Window.
Context {window:BatchWindow.t}.
Variables (bias pc:Z) (text:list Z) (e:State.state).
Hypotheses (adm:caller_conditions Equations.Zip215 bias pc text e) (remaining:(0<BatchWindow.remaining e)%nat)
 (shape:Image.matches pc (destination Equations.Zip215) text)
 (dispatch_code:DispatchNative.bound pc text) (score_code:ScoreArgsNative.bound pc text)
 (aligned:(bias+Decode.DecoderBytes.address) mod 64=0).
Local Notation f:=(Rows.frame e).
Local Notation T:=(BatchScalar.common_top Equations.Zip215 e).
Local Notation o:=(bias+pc).
Local Notation oc:=(bias+CommonBytes.address).
Local Notation policy:=(store_policy e).
Local Notation P:=(permissions Equations.Zip215 bias pc text e).
Let live : (0<Scatter.count e)%nat.
Proof. pose proof (BatchWindow.total e remaining);lia. Qed.

(* What the common preparation holds at the CALL of the table builder. *)
Record ready (u:state) : Prop := Ready {
 at_table : rip u=w64(oc+161);
 stack : reg u RSP=T-104;
 scratch_base : reg u RBX=scratch e;
 identity_address : reg u R12=reg e R8;
 prepared_address : reg u R13=f+768;
 mask_byte : 0<=reg u R14<256;
 bit : forall j,(j<8)%nat -> (Z.testbit (reg u R14) (Z.of_nat j)=true <-> EligibleLanes.candidate e j);
 key_bits : forall j,(j<8)%nat -> (Z.testbit (reg u R15) (Z.of_nat j)=true <-> RootDecision.decodes false e j);
 sig_bits : forall j,(j<8)%nat -> (Z.testbit (byte u (f+840)) (Z.of_nat j)=true <-> RootDecision.decodes true e j);
 staged : PrepareCopies.staged (byte e) (byte u) (scratch e) (ScalarInputs.encoding_ptr e) 8;
 key_rows : DecodedRows.geometry false e (ByteRanges.buffer_words (byte u) (BatchDecode.point e false));
 sig_rows : DecodedRows.geometry true e (ByteRanges.buffer_words (byte u) (BatchDecode.point e true));
 s_digits : forall j,(j<8)%nat -> let x:=ScalarReject.original_scalar e (BatchWindow.row e j) in
   let ds:=D.signed_digits (byte u) (scratch e+512) j in
   if x <? Curve25519.Scalar.L then Forall (fun d=> -8<=d<8) ds /\ Radix.number 16 ds=x else ds=repeat 0 64;
 links : BatchScalar.return_slots Equations.Zip215 bias o e (byte u);
 outputs : BatchScalar.saved_outputs Equations.Zip215 e (byte u);
 metadata : BatchWindow.metadata e (byte u);
 caller : BatchWindow.saved_caller e u;
 inputs : WrapperInputs.layout e (byte u);
 kept : WindowFacts.original e u
}.

Theorem live_window u : ready u -> exists n v,G.run P policy n u=Some v /\ ended (ScoredChunk.outputs Equations.Zip215 e) o e v.
Proof.
 intros [IP SP BX R12' R13' R14B R14' R15' Sig Staged Keys Sigs Sdigits Links Outs Meta [Saved BP] Layout Keep].
 destruct (batch_inputs _ _ _ _ _ adm live) as [Place [Borrow [_ [Maps [Idx Hash]]]]].
 pose proof (callee_image _ _ _ _ _ adm live) as Image.
 destruct (stack_ok _ Place) as [[SL SH] SA];destruct (scratch_ok _ Place) as [[DL DH] DA].
 pose proof (scratch_stack _ Place) as Apart.
 assert (TT:T=f-8) by (unfold BatchScalar.common_top;ring).
 pose proof (WindowFacts.child_fit _ _ _ _ _ Image (BatchScalar.in_common Equations.Zip215)) as CF.
 change PrepareNative.common with CommonBytes.address in CF.
 assert (CL:Z.of_nat(length common)=290) by reflexivity.
 (* table call *)
 destruct (entered (BlockAccess.text_only (bias+TableEntry.site) common) policy oc T CF
   (WindowFacts.child_ro _ _ _ _ _ Image (BatchScalar.in_common Equations.Zip215))
   ltac:(intros j J;apply Permissions.within_spec;change TableEntry.site with CommonBytes.address;lia)
   ltac:(rewrite TT;unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;apply store_policy_spec;left;rewrite TT in X;unfold span,Rows.frame,sp in *;lia)
   ltac:(replace (oc-6553+185) with (bias+KeyTable.ObjectBytes.address) by (rewrite <-builder_target;ring);
     pose proof (WindowFacts.child_fit _ _ _ _ _ Image (TableEntry.image Equations.Zip215));
     assert (0<Z.of_nat(length KeyTable.ObjectBytes.symbol_bytes)) by (vm_compute;reflexivity);unfold TableEntry.origin in *;lia)
   u (WindowFacts.child_loaded _ _ _ _ _ _ Image Keep (BatchScalar.in_common Equations.Zip215)) IP SP
   ltac:(rewrite BX;lia)) as (s & RunA & IPA & SPA & LinkA & DIA & SIA & DXA & RegsA & BytesA).
 pose proof (WindowFacts.original_after _ _ _ _ _ Keep RunA) as KeepA.
 destruct (TableUnwind.buffers Equations.Zip215 e Place) as [Place' Top'].
 assert (SPs:reg s RSP=TableEntry.frame Equations.Zip215 e) by (rewrite SPA;unfold TableEntry.frame;ring).
 assert (DIs:reg s RDI=TableEntry.point e) by (rewrite DIA,BX;reflexivity).
 assert (SIs:reg s RSI=TableEntry.tables e) by (rewrite SIA,BX;reflexivity).
 pose proof (WindowFacts.child_fit _ _ _ _ _ Image (TableEntry.image Equations.Zip215)) as KF.
 assert (KL:0<Z.of_nat(length KeyTable.ObjectBytes.symbol_bytes)) by (vm_compute;reflexivity).
 destruct (NativeBuilder.call bias s policy
   ltac:(rewrite IPA;replace (oc-6553+185) with (bias+KeyTable.ObjectBytes.address) by (rewrite <-builder_target;ring);
     symmetry;apply w64_small;unfold TableEntry.origin in KF;lia)
   DXA ltac:(rewrite SPs,DIs,SIs;exact Place') aligned
   ltac:(intros a bs M;split;[exact (WindowFacts.child_loaded _ _ _ _ _ _ Image KeepA (TableUnwind.images _ _ M))|
     exact (WindowFacts.child_fit _ _ _ _ _ Image (TableUnwind.images _ _ M))])
   ltac:(intros a bs M k K;exact (WindowFacts.child_ro _ _ _ _ _ Image (TableUnwind.images _ _ M) k K))
   ltac:(intros x X;rewrite SPs,DIs,SIs in X;apply store_policy_spec,(TableUnwind.loan Equations.Zip215 e Place x X)))
   as (initialized & Prefix & Center & nB & back & Body & BackIP & BackSP & BackSaved & BackKeep & BackSlots & Contents).
 rewrite SPs,DIs,SIs in *.
 pose proof (WindowFacts.original_after _ _ _ _ _ (WindowFacts.original_after _ _ _ _ _ KeepA Prefix) Body) as KeepB.
 assert (Frame:TableEntry.frame Equations.Zip215 e=T-112) by (unfold TableEntry.frame;ring).
 rewrite Frame in *.
 pose proof (Z.mod_pos_bound (T-112-48) 64 ltac:(lia)) as SPad.
 assert (StackU:forall x,T-104<=x<sp e+8 -> byte back x=byte u x).
 { intros x X;rewrite BackKeep;[apply BytesA;lia| |lia].
   unfold KeyTable.Frame.keep,KeyTable.Frame.staging,KeyTable.Frame.align64,KeyTable.Frame.allocation;
   change KeyTable.Frame.saved_size with 48.
   destruct Apart;unfold TableEntry.point,TableEntry.tables,ByteRanges.disjoint,Rows.frame,sp in *;rewrite TT in *;lia. }
 assert (ScrU:forall x,(scratch e<=x<scratch e+1024 \/ scratch e+2304<=x<scratch e+3584) -> byte back x=byte u x).
 { intros x X;rewrite BackKeep;[apply BytesA;destruct Apart;unfold ByteRanges.disjoint,Rows.frame,sp in *;rewrite TT in *;lia| |
     destruct Apart;unfold ByteRanges.disjoint,Rows.frame,sp in *;rewrite TT in *;lia].
   unfold KeyTable.Frame.keep,KeyTable.Frame.staging,KeyTable.Frame.align64,KeyTable.Frame.allocation;
   change KeyTable.Frame.saved_size with 48.
   destruct Apart;unfold TableEntry.point,TableEntry.tables,ByteRanges.disjoint,Rows.frame,sp in *;rewrite TT in *;lia. }
 assert (LU:forall a,T-104<=a -> a+8<=sp e+8 -> load 8 back a=load 8 u a)
   by (intros a A B;apply load_ext;intros i I;cbn in I;apply StackU;lia).
 assert (RB:forall g,In g SysV.callee_saved -> reg back g=reg u g).
 { intros g G;rewrite BackSaved by exact G;apply RegsA;destruct G as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate. }
 destruct Outs as (O24 & O32 & O16 & O40 & O8);rewrite TT in O24,O32,O16,O40,O8.
 change (ByteRanges.read_word (byte u) (f-8-24)) with (load 8 u (f-8-24)) in O24.
 change (ByteRanges.read_word (byte u) (f-8-32)) with (load 8 u (f-8-32)) in O32.
 change (ByteRanges.read_word (byte u) (f-8-16)) with (load 8 u (f-8-16)) in O16.
 change (ByteRanges.read_word (byte u) (f-8-40)) with (load 8 u (f-8-40)) in O40.
 change (ByteRanges.read_word (byte u) (f-8-8)) with (load 8 u (f-8-8)) in O8.
 destruct (PublishNative.published (PublishAccess.permissions bias T) policy oc T (f+768) CF
   (WindowFacts.child_ro _ _ _ _ _ Image (BatchScalar.in_common Equations.Zip215))
   ltac:(intros j J;apply Permissions.within_spec;lia)
   ltac:(rewrite TT;unfold Rows.frame,sp in *;lia) ltac:(unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;cbn [PublishAccess.permissions G.readable];eapply RegionAccess.byte_region;[left;reflexivity|lia])
   ltac:(intros x X;cbn [PublishAccess.permissions G.readable];eapply RegionAccess.byte_region;[right;left;reflexivity|lia])
   ltac:(intros x X;apply store_policy_spec;left;unfold span,Rows.frame,sp in *;lia)
   ltac:(rewrite TT;lia)
   back (WindowFacts.child_loaded _ _ _ _ _ _ Image KeepB (BatchScalar.in_common Equations.Zip215))
   ltac:(rewrite BackIP,LinkA;symmetry;apply w64_small;lia)
   ltac:(rewrite BackSP,w64_small by (rewrite TT;unfold Rows.frame,sp in *;lia);ring)
   ltac:(rewrite RB by (cbn;tauto);exact R13'))
   as (p & RunC & IPC & SPC & AXC & BXC & R12C & R13C & R14C & R15C & BPC & Ptrs & Flags & BytesC).
 rewrite LU,TT in IPC,BXC,R12C,R13C,R14C,R15C by (rewrite ?TT;unfold Rows.frame,sp in *;lia).
 rewrite O24 in R13C;rewrite O32 in R14C;rewrite O16 in R12C;rewrite O40 in R15C.
 rewrite RB in BPC by (cbn;tauto).
 pose proof (WindowFacts.original_after _ _ _ _ _ KeepB RunC) as KeepC.
 assert (PU:forall x,x<f+768 \/ f+840<=x -> (T-104<=x<sp e+8 \/ scratch e<=x<scratch e+1024 \/ scratch e+2304<=x<scratch e+3584) ->
   byte p x=byte u x).
 { intros x X Y;rewrite BytesC by lia;destruct Y as [Y|Y];[apply StackU,Y|apply ScrU,Y]. }
 assert (Size:(458<length text)%nat) by (destruct shape as [<- _];apply Nat.ltb_lt;vm_compute;reflexivity).
 assert (Prep:HashNative.prepared Equations.Zip215 bias pc e p).
 { constructor.
   - rewrite IPC;exact Links.
   - exact AXC.
   - rewrite SPC,TT;ring.
   - exact R15C.
   - intros j J;cbv zeta;replace (f+832+Z.of_nat j) with (f+768+64+Z.of_nat j) by ring;rewrite Flags by exact J.
     rewrite RB by (cbn;tauto);split;[destruct (Z.testbit _ _);[right|left];reflexivity|].
     rewrite <-HashLayout.candidate,<-(R14' _ J);destruct (Z.testbit _ _);cbn;split;congruence.
   - apply (WrapperInputs.preserve e (byte u));[|exact Layout].
     intros x X;apply PU;unfold WrapperInputs.needed,span in X;unfold Rows.frame,sp in *;[lia|rewrite TT;lia].
   - intros j sig k J K;rewrite PU;[apply Staged;assumption| |];unfold PrepareCopies.dest;destruct sig;
       destruct Apart;unfold ByteRanges.disjoint,Rows.frame,sp in *;lia.
   - exact KeepC. }
 destruct (HashNative.hashed Equations.Zip215 bias pc text e adm remaining dispatch_code Size p Prep)
   as (q & n & t & RunD1 & RunD2 & IPt & SPt & SavedT & DigestT & BytesT & KeepT).
 (* score arguments *)
 pose proof (WindowFacts.text_fit _ _ _ _ _ adm) as Fit.
 assert (Size':(539<length text)%nat) by (destruct shape as [<- _];apply Nat.ltb_lt;vm_compute;reflexivity).
 pose proof (WindowFacts.child_fit _ _ _ _ _ Image ScoreNative.scorer_image) as SF.
 assert (SL':0<Z.of_nat(length Zip215.DecodedBytes.symbol_bytes)) by (vm_compute;reflexivity).
 destruct (ScoreArgsNative.called (ScoreArgumentAccess.permissions o text f) policy bias pc f text score_code Fit Size'
   (WindowFacts.text_ro _ _ _ _ _ adm live)
   ltac:(intros j J;cbn [ScoreArgumentAccess.permissions G.executable];apply Permissions.within_spec;lia)
   ltac:(unfold Rows.frame,sp in *;lia)
   ltac:(unfold ScoreArgsNative.callee;lia)
   ltac:(intros x X;cbn [ScoreArgumentAccess.permissions G.readable];eapply RegionAccess.byte_region;[left;reflexivity|lia])
   ltac:(cbn [ScoreArgumentAccess.permissions G.readable];eapply RegionAccess.byte_region;[right;left;reflexivity|lia])
   ltac:(intros x X;cbn [ScoreArgumentAccess.permissions G.readable];eapply RegionAccess.byte_region;[right;right;left;reflexivity|lia])
   ltac:(intros x X;apply store_policy_spec;left;unfold span,Rows.frame,sp in *;lia)
   ltac:(intros x X;apply store_policy_spec;left;unfold span,Rows.frame,sp in *;lia)
   t (WindowFacts.text_loaded _ _ _ _ _ _ adm live KeepT)
   ltac:(rewrite IPt;symmetry;apply w64_small;lia) SPt)
   as (c0 & RunE & IPE & SPE & LinkE & DIE & SIE & DXE & CXE & R8E & R9E & RegsE & L832 & L840 & L848 & L856 & BytesE).
 pose proof (WindowFacts.original_after _ _ _ _ _ KeepT RunE) as KeepE.
 assert (RT:forall g,In g SysV.callee_saved -> reg c0 g=reg p g).
 { intros g G;rewrite RegsE by (destruct G as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate).
   apply SavedT;exact G. }
 assert (FU:forall x,f+864<=x<sp e+8 -> byte c0 x=byte u x).
 { intros x X;rewrite BytesE by lia;rewrite BytesT by (unfold Rows.frame,sp in *;lia).
   apply PU;[lia|left;rewrite TT;unfold Rows.frame,sp in *;lia]. }
 assert (SU:forall x,scratch e<=x<scratch e+1024 \/ scratch e+2304<=x<scratch e+3584 -> byte c0 x=byte u x).
 { intros x X;destruct Apart as [Ap|Ap];
   (rewrite BytesE by (unfold Rows.frame,sp in *;lia);rewrite BytesT by (unfold Rows.frame,sp in *;lia);
    apply PU;[unfold Rows.frame,sp in *;lia|right;exact X]). }
 assert (XU:forall x,~(sp e-16384<=x<sp e+8) -> ~(scratch e<=x<scratch e+25344) -> byte c0 x=byte u x).
 { intros x X Y;rewrite BytesE by (unfold Rows.frame,sp in *;lia);rewrite BytesT by (unfold Rows.frame,sp in *;lia).
   rewrite BytesC by (unfold Rows.frame,sp in *;lia);rewrite BackKeep;[apply BytesA;rewrite TT;unfold Rows.frame,sp in *;lia| |rewrite TT;unfold Rows.frame,sp in *;lia].
   unfold KeyTable.Frame.keep,KeyTable.Frame.staging,KeyTable.Frame.align64,KeyTable.Frame.allocation;
   change KeyTable.Frame.saved_size with 48.
   unfold TableEntry.point,TableEntry.tables,Rows.frame,sp in *;rewrite TT in *;lia. }
 assert (V840:byte t (f+840)=byte u (f+840)).
 { rewrite BytesT by (unfold Rows.frame,sp in *;lia);apply PU;[lia|left;rewrite TT;unfold Rows.frame,sp in *;lia]. }
 assert (KeysS:DecodedRows.geometry false e (DecodedRows.buffer false e s)).
 { apply (DecodedRows.keep false e u);[|exact Keys].
   intros x X;apply BytesA;destruct Apart;unfold span,BatchDecode.point,BatchDecode.point_offset,ByteRanges.disjoint,Rows.frame,sp in *;
   rewrite TT;lia. }
 pose proof (PreparedTables.meaning e _ (byte back) KeysS Contents) as TabB.
 assert (En:ScoreNative.entered bias pc e c0).
 { constructor.
   - rewrite IPE;symmetry;apply w64_small;unfold ScoreArgsNative.callee;lia.
   - exact SPE.
   - exact LinkE.
   - exact DIE.
   - rewrite SIE,SavedT,R15C by (cbn;tauto);unfold BatchDecode.point,BatchDecode.point_offset;apply w64_small;lia.
   - rewrite DXE;unfold byte;apply Z.mod_pos_bound;lia.
   - intros j J;rewrite DXE,V840;exact (Sig j J).
   - exact CXE.
   - rewrite R8E,SavedT,R14C by (cbn;tauto);reflexivity.
   - rewrite R9E,SavedT,R13C by (cbn;tauto);unfold Scatter.count;rewrite Z2Nat.id;[reflexivity|].
     pose proof (Return.reg_range e RSI);lia.
   - rewrite L832;destruct Layout as [[_ B9] _];rewrite <-B9;change (load 8 t (f+944)=load 8 u (f+944)).
     apply load_ext;intros i I;cbn in I;rewrite BytesT by (unfold Rows.frame,sp in *;lia).
     apply PU;[lia|left;rewrite TT;unfold Rows.frame,sp in *;lia].
   - rewrite L840,SavedT,R15C by (cbn;tauto);apply w64_small;lia.
   - exact L848.
   - intros j J;cbv zeta.
     assert (E:load 8 c0 (f+768+8*Z.of_nat j)=load 8 p (f+768+8*Z.of_nat j)).
     { apply load_ext;intros i I;cbn in I;rewrite BytesE by lia;apply BytesT;unfold Rows.frame,sp in *;lia. }
     rewrite E,Ptrs by exact J;rewrite !RB by (cbn;tauto);rewrite BX,R12'.
     destruct (Z.testbit (reg u R15) (Z.of_nat j)) eqn:B.
     + split;[intros _;apply w64_small;unfold PrepareChunk.Caller.table_offset,PrepareChunk.Caller.tables_offset,
         PrepareChunk.Caller.table_stride;lia|intros N;exfalso;apply N,(proj1 (R15' j J)),B].
     + split;[intros D;apply (proj2 (R15' j J)) in D;congruence|reflexivity].
   - intros j J;cbv zeta.
     assert (E:byte c0 (f+856+Z.of_nat j)=byte p (f+832+Z.of_nat j)).
     { rewrite <-(Symbolic.byte_of_load8 c0 (f+856) (Z.of_nat j)),L856,Symbolic.byte_of_load8 by lia.
       apply BytesT;unfold Rows.frame,sp in *;lia. }
     rewrite E;exact (HashNative.flags _ _ _ _ _ Prep j J).
   - destruct Meta as [Count Slots];split.
     + rewrite <-Count;apply read_same;intros k K;apply FU;unfold Rows.frame,sp in *;lia.
     + intros j J;rewrite <-(Slots j J);apply read_same;intros k K;apply FU;unfold IndexStores.index_slot,Rows.frame,sp in *;lia.
   - intros j J El;rewrite <-(DigestT j J El);unfold ScalarSpec.lane_input;f_equal;apply map_ext_in;intros i I.
     apply in_seq in I;unfold ByteRanges.buffer_words;apply read_same;intros k K;apply BytesE;lia.
   - intros j J;cbv zeta;specialize (Sdigits j J);cbv zeta in Sdigits.
     replace (D.signed_digits (byte c0) (scratch e+512) j) with (D.signed_digits (byte u) (scratch e+512) j);[exact Sdigits|].
     unfold D.signed_digits;apply map_ext_in;intros k K;apply in_seq in K;f_equal;symmetry;apply SU;lia.
   - apply (PreparedTables.keep e (byte back) (byte c0));[|exact TabB].
     intros x X;unfold span,TableEntry.tables in X;destruct Apart as [Ap|Ap];
     (rewrite BytesE by (unfold Rows.frame,sp in *;lia);rewrite BytesT by (unfold Rows.frame,sp in *;lia);
      apply BytesC;unfold Rows.frame,sp in *;lia).
   - apply (DecodedRows.keep true e u c0);[|exact Sigs].
     intros x X;apply SU;unfold span,BatchDecode.point,BatchDecode.point_offset in X;lia.
   - exact KeepE. }
 destruct (ScoreNative.scored bias pc text e adm remaining (LadderNative.call bias pc text e adm remaining) c0 En)
   as (n6 & t6' & m6 & t6 & RunS & RunScat & IP6 & SP6 & AX6 & Saved6 & Outs6 & Bytes6 & Keep6).
 (* window decision *)
 destruct (ExitNative.scored (ExitAccess.permissions o text (sp e)) policy o (sp e) text (ExitNative.linked _ _ _ shape) Fit
   (WindowFacts.text_ro _ _ _ _ _ adm live)
   ltac:(intros j J;cbn [ExitAccess.permissions LeaveAccess.permissions G.executable];apply Permissions.within_spec;lia)
   ltac:(unfold Rows.frame,sp in *;lia)
   ltac:(intros x X;cbn [ExitAccess.permissions LeaveAccess.permissions G.readable];apply Permissions.within_spec;lia)
   t6 (WindowFacts.text_loaded _ _ _ _ _ _ adm live Keep6)
   ltac:(rewrite IP6;symmetry;apply w64_small;lia)
   ltac:(rewrite SP6;unfold Rows.frame;reflexivity))
   as (k & v & RunG & SameG & AXG & BPG & Out).
 exists (4+(IdentityAccess.ticks+(nB+(20+(12+(n+(15+(n6+(m6+k)))))))))%nat,v;split.
 { repeat (eapply Permissions.run_append;[widen|]);widen. }
 pose proof (BatchWindow.total e remaining) as Total.
 destruct Idx as [Range Inj].
 assert (Six:forall x,~(sp e-16384<=x<f) -> (forall j,(j<BatchWindow.active e)%nat ->
   x<>output e+Z.of_nat(Scatter.position e (BatchWindow.first+j))) -> byte v x=byte c0 x)
   by (intros x X Y;rewrite SameG;exact (Bytes6 x X Y)).
 assert (OutStack:forall i,(i<Scatter.count e)%nat -> ~(sp e-16384<=output e+Z.of_nat(Scatter.position e i)<sp e+8) /\
   ~(scratch e<=output e+Z.of_nat(Scatter.position e i)<scratch e+25344)).
 { intros i I;specialize (Range i I);destruct (out_stack _ Place);destruct (out_scratch _ Place);
   unfold ByteRanges.disjoint in *;split;lia. }
 assert (TopV:forall x,sp e-40<=x<sp e+8 -> byte v x=byte u x).
 { intros x X;rewrite Six;[apply FU;unfold Rows.frame,sp in *;lia|unfold Rows.frame,sp in *;lia|].
   intros j J E;unfold BatchWindow.active in J;destruct (OutStack (BatchWindow.first+j)%nat ltac:(lia)) as [A _];apply A;lia. }
 assert (Prot:forall x,BatchWindow.protected e x -> byte v x=byte u x).
 { intros x X;destruct (BatchWindow.cases _ _ X) as [Slot|[_ [_ (i & I & ->)]]];[apply TopV;unfold BatchWindow.stack_slot in Slot;lia|].
   destruct (OutStack i ltac:(lia)) as [A B].
   rewrite Six;[apply XU;assumption|unfold Rows.frame,sp in *;lia|].
   intros j J E;unfold BatchWindow.active in J;assert (EP:Scatter.position e i=Scatter.position e (BatchWindow.first+j)) by lia.
   apply Inj in EP;lia. }
 assert (SavedV:BatchWindow.saved e (byte v)) by (intros x X;rewrite Prot by exact X;exact (Saved x X)).
 assert (R12v:reg t6 R12=Z.of_nat(BatchWindow.remaining e-8)).
 { rewrite Saved6 by (cbn;tauto);rewrite RegsE by discriminate;rewrite SavedT by (cbn;tauto);rewrite R12C.
   exact (BatchWindow.live_count e). }
 assert (BPv:reg t6 RBP=reg e RBP).
 { rewrite Saved6 by (cbn;tauto);rewrite RegsE by discriminate;rewrite SavedT by (cbn;tauto);rewrite BPC;exact BP. }
 assert (Stop:ExitNative.stopping t6=(BatchWindow.remaining e<=?8)%nat).
 { unfold ExitNative.stopping;rewrite AX6,R12v;change (1 mod 2^32=?0) with false;cbn [orb].
   destruct (Nat.leb_spec (BatchWindow.remaining e) 8);[replace (BatchWindow.remaining e-8)%nat with 0%nat by lia;reflexivity|].
   apply Z.eqb_neq;lia. }
 rewrite Stop in Out.
 split;[exact (WindowFacts.original_after _ _ _ _ _ Keep6 RunG)|].
 split;[rewrite AXG;exact AX6|].
 split;[intros j J;destruct (Outs6 j J) as (b & B & A);exists b;rewrite SameG;exact (conj B A)|].
 revert Out;destruct (Nat.leb_spec (BatchWindow.remaining e) 8) as [Short|Long];intro Out.
 - left;split;[exact Short|].
   destruct Out as (IPv & SPv & BXv & R12v' & R13v & R14v & R15v).
   pose proof (BatchWindow.raw_saved _ _ Saved) as Raw.
   assert (Slot:forall i r,nth_error Image.saved i=Some r -> load 8 t6 (sp e-8*(1+Z.of_nat i))=reg e (Instructions.gpr_nat r)).
   { intros i r N;assert (I:(i<5)%nat) by (change 5%nat with (length Image.saved);apply nth_error_Some;congruence).
     rewrite <-(saved_word e i r N).
     change (ByteRanges.read_word (byte t6) (sp e-8*(1+Z.of_nat i))=ByteRanges.read_word (saved_memory e) (sp e-8*(1+Z.of_nat i))).
     apply read_same;intros x X;rewrite <-SameG,TopV by lia;apply Raw;lia. }
   assert (Ret:returned e v).
   { split;[|split;[exact SPv|]].
     - rewrite IPv;transitivity (w64 (load 8 t6 (sp e)));[symmetry;apply w64_small,load8_range|f_equal].
       change (ByteRanges.read_word (byte t6) (sp e)=ByteRanges.read_word (byte e) (sp e)).
       apply read_same;intros x X;apply Keep6;unfold Return.writable,span;
         destruct (out_stack _ Place);destruct Apart;unfold ByteRanges.disjoint in *;lia.
     - intros r R;cbn in R;destruct R as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
       + change (reg v RBX=reg e RBX);rewrite BXv;exact (Slot 0%nat 3%nat eq_refl).
       + change (reg v RBP=reg e RBP);rewrite BPG;exact BPv.
       + change (reg v R12=reg e R12);rewrite R12v';exact (Slot 1%nat 12%nat eq_refl).
       + change (reg v R13=reg e R13);rewrite R13v;exact (Slot 2%nat 13%nat eq_refl).
       + change (reg v R14=reg e R14);rewrite R14v;exact (Slot 3%nat 14%nat eq_refl).
       + change (reg v R15=reg e R15);rewrite R15v;exact (Slot 4%nat 15%nat eq_refl). }
   unfold final_frame;destruct BatchWindow.first;[exact Ret|exact (conj Ret SavedV)].
 - right;split;[exact Long|].
   destruct Out as (IPv & _ & Regs).
   assert (RV:forall g,In g SysV.callee_saved -> reg v g=reg p g).
   { intros g G;rewrite Regs,Saved6 by exact G;exact (RT g G). }
   split;[rewrite IPv;f_equal|split;[rewrite Regs;exact SP6|split;[rewrite Regs;exact R12v|split]]].
   + split;[exact SavedV|change (reg v RBP=reg e RBP);rewrite Regs;exact BPv].
   + constructor.
     * change (reg v R15=scratch e /\ reg v R13=reg e RSI /\ reg v R14=output e).
       rewrite !RV by (cbn;tauto);rewrite R15C,R13C,R14C;tauto.
     * change (BatchWindow.next_descriptor e (reg v RBX));rewrite RV,BXC by (cbn;tauto);exact O8.
     * destruct Layout as [Tab _];apply (CallerSpills.keep_tables e (byte u));[|exact Tab].
       intros x X;change (byte v x=byte u x);rewrite Six;[apply FU;unfold Rows.frame,sp in *;lia|unfold Rows.frame,sp in *;lia|].
       intros j J E;unfold BatchWindow.active in J;destruct (OutStack (BatchWindow.first+j)%nat ltac:(lia)) as [A _];apply A;
       unfold Rows.frame,sp in *;lia.
Qed.
End Window.
