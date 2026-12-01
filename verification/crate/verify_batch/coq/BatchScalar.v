From Machine.core.theory Require Basics.
From Machine Require sym.cursors.CursorSegment.
From Machine Require sym.cursors.ScalarRefinement.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.ScalarBytes sym.cursors.ScalarWords sym.cursors.PreservedRegister sym.cursors.MappedFetch sym.cursors.LinkedRun sym.regions.ByteMemory sym.regions.FlatMemory
 sym.regions.MemoryGeometry core.theory.WriteTrace sym.packing.PackedMemory.
From Ed25519Simd.SignatureScalar Require ObjectBytes OrderBytes Object Audit Program.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require Import Policy Rows Image Return LoadedImage PrepareNative.
From Ed25519Simd.VerifyBatch Require ScalarInputs WrapperInputs.
Import ListNotations. From Ed25519Simd.VerifyBatch Require BatchWindow.
Local Open Scope Z_scope.

Definition first_symbol pol := match pol with Zip215=>common end.
Definition to_scalar bias := segment (bias+common) CommonBytes.symbol_bytes 17.
Definition scalar_code := SignatureScalar.ObjectBytes.symbol_bytes.
Definition scalar_size := Z.of_nat(length scalar_code).
Definition scalar_call bias ks p :=
 let s:=machine p in
 if ip p=?bias+scalar then
 if list_eq_dec Z.eq_dec (snapshot (mem s) (bias+scalar) (length scalar_code)) scalar_code then
   let '(back,t):=SignatureScalar.Program.run scalar scalar_size OrderBytes.address bias s ks in
   let writes:=SignatureScalar.Audit.digit_writes scalar scalar_size OrderBytes.address bias s ks in
   Some(Cursor back t (carry p) (log p++writes))
 else None else None.

(* The scalar model indexes its mask bits by lane, then register. The
   decoder takes the architectural opmask register first. Its initial bank
   is the one produced by the scalar compare and recoding instructions. *)
Definition outgoing_masks bias s incoming k j :=
 MaskedWords.mask (SignatureScalar.Program.lanes scalar OrderBytes.address bias s incoming j) k.
Definition common_top pol e := Rows.frame e-8-(match pol with Zip215=>0 end).

Lemma in_common pol : In (common,CommonBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;left;reflexivity. Qed.
Lemma in_scalar pol : In (scalar,scalar_code) (children pol).
Proof. apply in_or_app;left;right;left;reflexivity. Qed.

Section Loaded.
Variables (pol:policy) (bias:Z) (e:cpu).
Hypothesis image : loaded pol bias (mem e) (writable e).
Lemma mapped_now p addr text : accounted e (writable e) p ->
 In (addr,text) (children pol) ->
 mapped (mem(machine p)) (bias+addr) text /\
 (forall x,bias+addr<=x<bias+addr+Z.of_nat(length text)->~writable e x).
Proof. intros Acc Code;exact (CursorSegment.current (LoadedImage.symbol_available image Code) Acc). Qed.
Lemma mapped_word addr text : In (addr,text) (children pol) -> 0<Z.of_nat(length text) -> word64(bias+addr).
Proof. intros I N;destruct(proj1(symbols _ _ _ _ image _ _ I));unfold word64;lia. Qed.
End Loaded.

Local Lemma ret_memory slide pc s : mem(snd(caller_step slide pc LinkedCalls.Return s))=mem s.
Proof. reflexivity. Qed.
Lemma scalar_returns bias s ks ret top :
 word64 top -> regs s 4%nat=top -> read_word (mem s) top=ret -> word64 ret ->
 disjoint (regs s 7%nat) 512 top 8 ->
 let '(ip,out):=SignatureScalar.Program.run scalar scalar_size OrderBytes.address bias s ks in
 ip=ret /\ regs out 4%nat=word(top+8).
Proof.
 intros Top SP Return Ret Sep.
 set (last:=SignatureScalar.Program.body scalar OrderBytes.address bias s ks).
 assert (Stack:regs last 4%nat=top).
 { unfold last,SignatureScalar.Program.body;rewrite upper_registers;exact SP. }
 change (word (read_word (mem last) (word(regs last 4%nat)))=ret /\ word(regs last 4%nat+8)=word(top+8)).
 rewrite Stack,(word_fits _ Top). split;[|reflexivity].
 pose proof (SignatureScalar.Audit.write_footprint _ _ _ _ SignatureScalar.Object.assembled_signature_scalar_correct bias s ks) as [W M].
 change (forall x,mem(snd(caller_step bias (scalar+scalar_size-1) LinkedCalls.Return last)) x=WriteTrace.replay (mem s) (SignatureScalar.Audit.digit_writes scalar scalar_size OrderBytes.address bias s ks) x) in M.
 rewrite ret_memory in M.
 assert (Same:read_word (mem last) top=read_word (mem s) top).
 { apply preserved_read with (outside:=fun x=>~SignatureScalar.Audit.output s x).
   - intros x Outside.
     rewrite M;apply (WriteTrace.frame _ _ W),Outside.
   - intros k K;unfold SignatureScalar.Audit.output,disjoint in *;change (0<=k<8) in K;lia. }
 now rewrite Same, Return, (word_fits _ Ret).
Qed.

Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition input_view e p := well_formed(machine p) /\
 ScalarInputs.matrix e (machine p) /\ BatchWindow.metadata e (mem(machine p)) /\ BatchWindow.saved_caller e (machine p) /\
 regs(machine p) 2%nat=regs e 8%nat /\ regs(machine p) 15%nat=Return.scratch e /\
 WrapperInputs.layout e (mem(machine p)).
Definition arguments e p top :=
 regs (machine p) 4%nat=top /\ regs (machine p) 7%nat=Return.scratch e /\
 regs (machine p) 6%nat=Rows.frame e+512 /\ regs(machine p) 1%nat=Rows.frame e+768 /\ Prologue.output_registers e (machine p) /\
 regs(machine p) 12%nat=BatchWindow.next_count e /\ input_view e p.

Definition caller_word entry e m :=
 read_word m (Rows.frame e-8)=word(entry+offset Prepared).
Definition return_slots (_:policy) (_:Z) := caller_word.

Lemma slots_preserved pol bias entry e m m' :
 (forall x,common_top pol e<=x<Rows.frame e -> m' x=m x) ->
 return_slots pol bias entry e m -> return_slots pol bias entry e m'.
Proof.
 intros Same Root;unfold return_slots,caller_word in *;rewrite <-Root;apply Basics.read_le_ext.
   intros k K;apply Same;unfold common_top;destruct pol;lia.
Qed.

Definition saved_outputs pol e m :=
 let top:=common_top pol e in
 read_word m (top-24)=regs e 6%nat /\ read_word m (top-32)=Return.output e /\ read_word m (top-16)=BatchWindow.next_count e /\ read_word m (top-40)=Return.scratch e /\
 BatchWindow.next_descriptor e (read_word m (top-8)).

Lemma keep_saved_outputs pol e m m' :
 preserved (fun x=>common_top pol e-40<=x<common_top pol e) m m' ->
 saved_outputs pol e m -> saved_outputs pol e m'.
Proof.
 intros M [C [O [L [S Cursor]]]];unfold saved_outputs;repeat split;[rewrite <-C|rewrite <-O|rewrite <-L|rewrite <-S|intros Long;rewrite <-(Cursor Long)].
 all: apply preserved_read with (outside:=fun x=>common_top pol e-40<=x<common_top pol e);[exact M|intros k K;change (0<=k<8) in K;lia].
Qed.

Definition post pol bias entry e p :=
 ip p=bias+common+65 /\ regs (machine p) 4%nat=common_top pol e-104 /\
 accounted e (writable e) p /\ return_slots pol bias entry e (mem(machine p)) /\ saved_outputs pol e (mem(machine p)) /\
 ((0<BatchWindow.remaining e)%nat -> ScalarInputs.borrowed e -> ScalarInputs.recoded e (machine p) /\ ScalarInputs.copy_ready e (machine p) /\ BatchWindow.metadata e (mem(machine p)) /\ BatchWindow.saved_caller e (machine p)).
(* Concrete CALL and argument table at the boundary with the scalar callee. *)
Record scalar_site pol bias e (p:cursor) := ScalarSite {
  site_output : regs(machine p) 7%nat=Return.scratch e+512;
  site_inputs : regs(machine p) 6%nat=common_top pol e-104;
  site_stack : regs(machine p) 4%nat=common_top pol e-112;
  site_return : read_word (mem(machine p)) (common_top pol e-112)=word(bias+common+65);
  site_address : ip p=bias+scalar;
  site_accounted : accounted e (writable e) p;
  site_pointers : forall j,(j<8)%nat ->
    SignatureScalar.Audit.ptr (machine p) j=word(32+ScalarReject.sig_ptr e (BatchWindow.row e j))
}.
Lemma through_scalar pol bias entry e p ks : LoadedImage.environment pol bias e ->
 accounted e (writable e) p -> ip p=bias+common -> arguments e p (common_top pol e) ->
 return_slots pol bias entry e (mem(machine p)) -> BatchWindow.next_descriptor e (regs(machine p) 3%nat) ->
 exists q, bind (to_scalar bias p) (scalar_call bias ks)=Some q /\ post pol bias entry e q /\
 exists v,to_scalar bias p=Some v /\ scalar_site pol bias e v.
Proof.
 intros Site Acc At [SP [DI [SI [Meta [[Count Out] [Left [Words [Matrix [Indices [[Spills BP] [Id [Scratch Fields0]]]]]]]] ]]]] Slots ZipBx;pose proof Site as [Place Image].
 set (top:=common_top pol e) in *.
 destruct (stack_ok _ Place) as [[Lo Hi] _]. assert (Pos:words_fit top).
 { unfold top,common_top,words_fit,Rows.frame,sp in *;destruct pol;lia. }
 assert (Table:fits64 (regs (machine p) 6%nat) 128) by (rewrite SI;unfold fits64,Rows.frame,sp in *;lia).
 assert (Apart:disjoint (top-40) 40 (regs (machine p) 6%nat+64) 64).
 { rewrite SI;unfold disjoint,top,common_top;destruct pol;lia. }
 destruct (common_dispatch bias _ (carry p) top SP Pos
     (mapped_word _ _ _ Image _ _ (in_scalar _) ltac:(vm_compute;reflexivity)) Table Apart) as [t [ws [R [[PC [Stack [Src [Dst [Ret [BX [R15 [Selected Fallback]]]]]]]] [W [Spilled Fields]]]]]].
 assert (Safe:confined (writable e) ws).
 { eapply Forall_impl;[|exact W];intros w K x X;specialize(K x X);left.
   unfold span,stack_range,top,common_top,Rows.frame,sp in *;destruct pol;lia. }
 destruct(CursorSegment.advance _ _ _ (off:=0) (LoadedImage.symbol_available Image (in_common _)) Acc ltac:(rewrite Z.add_0_r;exact At) R Safe) as [Next A].
 set (v:=LinkedRun.finish (bias+common) p (t,ws)) in *.
 assert (Target:ip v=bias+scalar) by (unfold v;cbn [LinkedRun.finish ip];unfold absolute;rewrite PC;ring).
 destruct(mapped_now _ _ _ Image _ _ _ A (in_scalar _)) as [ImageScalar _].
 assert (StackRet:word64(bias+common+65)).
 { destruct(proj1(symbols _ _ _ _ Image _ _ (in_common _))) as [L U].
   change (Z.of_nat(length CommonBytes.symbol_bytes)) with 290 in U;unfold word64;lia. }
 assert (Dest:regs (machine v) 7%nat=Return.scratch e+512).
 { change (regs (cpu_state t) 7%nat=Return.scratch e+512);rewrite Dst,DI.
   apply word_fits;destruct(scratch_ok _ Place) as [[L U] _];unfold word64;lia. }
 assert (Enough:disjoint (regs(machine v) 7%nat) 512 (top-112) 8).
 { rewrite Dest;destruct (scratch_stack _ Place);unfold disjoint,top,common_top,Rows.frame,sp in *;destruct pol;lia. }
 assert (Ptr:forall j,(j<8)%nat -> SignatureScalar.Audit.ptr (machine v) j=
   word(32+ScalarReject.sig_ptr e (BatchWindow.row e j))).
 { intros j J;unfold SignatureScalar.Audit.ptr;change (read_word (mem(cpu_state t)) (regs(cpu_state t) 6%nat+8*Z.of_nat j)=word(32+ScalarReject.sig_ptr e (BatchWindow.row e j))).
       rewrite Src,Fields by exact J;unfold ptr_row;rewrite SI.
       exact (f_equal (fun a=>word(32+a)) (Matrix j true J)). }
 pose proof (scalar_returns bias (machine v) ks (bias+common+65) (top-112)
    ltac:(unfold words_fit,word64 in *;lia) Stack ltac:(change (read_word (mem(cpu_state t)) (top-112)=bias+common+65);rewrite Ret;apply word_fits,StackRet)
    StackRet Enough) as Back.
 pose proof (SignatureScalar.Audit.write_footprint _ _ _ _ SignatureScalar.Object.assembled_signature_scalar_correct
      bias (machine v) ks) as [Inside Memory].
 fold scalar_code in Inside,Memory;fold scalar_size scalar in Inside,Memory.
 destruct(SignatureScalar.Program.run scalar scalar_size OrderBytes.address bias (machine v) ks) as [resume_ip out] eqn:Call.
 destruct Back as [Back Rest].
 unfold to_scalar;rewrite Next;cbn [bind];unfold scalar_call;rewrite Target,Z.eqb_refl,(snapshot_mapped _ _ _ ImageScalar).
 destruct (list_eq_dec _ _ _) as [_|Bad];[|contradiction].
 rewrite Call; eexists;split;[reflexivity|]. split.
 2:{ exists v;split;[reflexivity|constructor;assumption]. }
 unfold post;cbn [ip machine];split;[exact Back|].
 split;[rewrite Rest,word_fits;unfold words_fit,word64 in *;lia|].
 split.
 - apply append_accounted;[exact A| |exact Memory]. eapply Forall_impl;[|exact Inside].
   intros w K x X;specialize (K x X);right;left;unfold SignatureScalar.Audit.output in K;rewrite Dest in K;unfold span;lia.
 - split.
   + eapply slots_preserved;[|exact Slots]. intros x X;cbn [machine].
   rewrite Memory,(WriteTrace.frame _ _ Inside).
     * change (mem (cpu_state t) x=mem (machine p) x).
     rewrite (steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ R));apply (WriteTrace.frame _ _ W).
     unfold stack_range;fold top in X;lia.
     * unfold SignatureScalar.Audit.output;rewrite Dest;destruct (scratch_stack _ Place);
     unfold common_top,Rows.frame,sp in *;destruct pol;lia.
   + split.
     * unfold saved_outputs;fold top;destruct Spilled as [C [O [L12 [S15 B3]]]].
     rewrite Count,(word_fits _ (proj1(initial_cpu _ Place) 6%nat)) in C.
     rewrite Out in O;rewrite (word_fits (Return.output e) (proj1(initial_cpu _ Place) 2%nat)) in O.
     rewrite Left in L12;assert (Fit:word64(BatchWindow.next_count e)) by
       (rewrite BatchWindow.live_count by exact (initial_cpu _ Place);pose proof(proj1(initial_cpu _ Place) 6%nat);rewrite BatchWindow.rest;unfold Scatter.count,word64 in *;lia).
     rewrite (word_fits _ Fit) in L12;rewrite Scratch,(word_fits (Return.scratch e) (proj1(initial_cpu _ Place) 1%nat)) in S15.
     repeat split;[rewrite <-C|rewrite <-O|rewrite <-L12|rewrite <-S15|intros Long;rewrite (ZipBx Long),ScalarRefinement.word_idempotent in B3;rewrite <-B3].
     all: apply preserved_read with (outside:=fun x=>~SignatureScalar.Audit.output (machine v) x).
     all: try (intros x X;cbn [machine];rewrite Memory;apply (WriteTrace.frame _ _ Inside),X).
     all: intros k K;change (0<=k<8) in K;unfold SignatureScalar.Audit.output;rewrite Dest;
       destruct(scratch_stack _ Place);unfold top,common_top,Rows.frame,sp in *;destruct pol;lia.
     * intros Full Borrow. assert (Data:byte_memory (mem out) /\ ScalarInputs.recoded e out).
       { eapply (ScalarInputs.from_call pol bias e v ks top resume_ip out);
         [exact Site|exact A|exact (segment_wf _ _ _ _ _ Words Next)|
          unfold top,common_top,Rows.frame,sp in *;destruct pol;lia|exact Dest|exact Src|exact Stack|exact Borrow|exact Full| |exact Call].
       exact Ptr. }
       assert (FrameBytes:forall x,Rows.frame e+512<=x<sp e \/ BatchWindow.external_byte e x -> mem out x=mem(machine p) x).
       { intros x X;rewrite Memory,(WriteTrace.frame _ _ Inside).
         - change (mem (cpu_state t) x=mem(machine p) x).
           rewrite (steps_memory _ _ _ _ _ (run_steps _ _ _ _ _ _ R));apply (WriteTrace.frame _ _ W).
           unfold stack_range,top,common_top,BatchWindow.external_byte,Rows.frame,sp in *;destruct pol;lia.
         - unfold SignatureScalar.Audit.output;rewrite Dest;destruct (scratch_stack _ Place);
           unfold BatchWindow.external_byte,Rows.frame,sp in *;lia. }
       split;[exact (proj2 Data)|]. split.
       2:{ split;[eapply IndexStores.metadata_preserved;[|exact Indices];intros x X;apply FrameBytes;unfold Rows.frame,sp in *;lia|].
           split;[intros x X;pose proof (BatchWindow.geometry _ _ X) as G;rewrite (FrameBytes x ltac:(destruct G as [G|G];[left;unfold Rows.frame,sp in *;lia|right;exact G]));apply Spills,X|].
           assert (BPout:regs out 5%nat=regs(machine v) 5%nat) by
             (change (regs(snd(resume_ip,out)) 5%nat=regs(machine v) 5%nat);rewrite <-Call;reflexivity).
           exact (eq_trans BPout (eq_trans (PreservedRegister.run_keeps_at 5 _ CommonBytes.symbol_bytes ltac:(vm_compute;reflexivity) 17 0 _ _ _ _ ltac:(vm_compute;reflexivity) R) BP)). }
       split;[exact (proj1 Data)|]. split.
       { intros j sig J;rewrite <- (Matrix j sig J);apply Basics.read_le_ext;
         intros k K;apply FrameBytes;destruct sig;unfold Rows.frame,sp in *;lia. }
       assert (Keep:regs out 3%nat=regs (machine v) 3%nat /\ regs out 15%nat=regs(machine v) 15%nat).
       { change (regs (snd (resume_ip,out)) 3%nat=regs(machine v) 3%nat /\ regs (snd(resume_ip,out)) 15%nat=regs(machine v) 15%nat).
         rewrite <- Call;split;reflexivity. }
       assert (Sel:regs out 13%nat=regs(machine v) 13%nat) by
         (change (regs(snd(resume_ip,out)) 13%nat=regs(machine v) 13%nat);rewrite <-Call;reflexivity).
       split;[exact (eq_trans (proj1 Keep) (eq_trans BX DI))|split;[exact (eq_trans (proj2 Keep) (eq_trans R15 SI))|split;[exact (eq_trans Sel (eq_trans Selected Meta))|]]].
       split;[change (regs(snd(resume_ip,out)) 12%nat=regs e 8%nat);rewrite <-Call;exact (eq_trans Fallback Id)|].
       eapply WrapperInputs.preserve;[|exact Fields0];intros x X;apply FrameBytes;unfold WrapperInputs.needed,span,Rows.frame,sp in *;lia.
Qed.

End Iteration.
