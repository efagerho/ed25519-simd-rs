(* The whole ladder, from the ABI entry through RET, on one live core state. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.cursors.StoreHistory
 sym.regions.ByteMemory sym.regions.FlatMemory core.theory.WriteTrace sym.regions.RegionResult.
From Machine.core Require Bits State.
From Machine.core.theory Require Permissions Images.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.CursorRun sym.cursors.FetchSim sym.regions.RegionABI.
From Curve25519.group Require Import Affine Representation DoubleScalar.
From Ed25519Simd Require Import Wide51 PointResults.
From Ed25519Simd.FullLadder Require Import LinkedBytes Operands Execution Native Audit LoopFrame.
From Ed25519Simd.FullLadder Require Import FirstStage.
From Ed25519Simd.FullLadder Require StageEntry NativeSeed SeedPoint SeedAccess
 RoundOperands TopCall TopPoint TopPair TopPairCore LoopReady LoopAccess LoopProduct.
Import ListNotations. Local Open Scope Z_scope.
Local Notation region:=Audit.footprint.
Local Notation policy:=Audit.store_policy.
Lemma inner s x:LoopFrame.writable s x -> region s x.
Proof. unfold LoopFrame.writable,region,top;lia. Qed.
Lemma outside slide s a bs : placement slide s -> In (a,bs) texts ->
 forall x,slide+a<=x<slide+a+Z.of_nat(length bs) -> ~region s x.
Proof.
 intros P I;destruct (loaded_images _ _ P _ _ (LoopReady.sizes _ _ I)) as [_ [Pt Stack]].
 unfold disjoint,region,top in *;intros;lia.
Qed.
Lemma maps slide s p q : placement slide s -> LoopReady.loaded slide (mem(machine p)) ->
 StoreHistory.extends (region s) p q -> LoopReady.loaded slide (mem(machine q)).
Proof. intros P Map Hist a bs I;eapply StoreHistory.image;[exact Hist|apply Map,I|apply outside;assumption]. Qed.
Lemma native_prefix slide s p q : placement slide s -> ip p=slide+entry_pc ->
 well_formed(machine p) -> mapped (mem(machine p)) (slide+entry_pc) symbol_bytes ->
 segment (slide+entry_pc) symbol_bytes 18 p=Some q -> StoreHistory.extends (region s) p q ->
 CursorRun.checked (permissions slide s) (policy s) p q.
Proof.
 intros P At W Map Seg [ws [Log [Safe _]]] ks c PC R.
 pose proof (proj1(loaded_images _ _ P _ _ (or_introl eq_refl))) as Fit.
 assert (Apart:forall x,slide+entry_pc<=x<slide+entry_pc+Z.of_nat(length symbol_bytes) -> ~region s x)
   by (apply outside;[exact P|left;reflexivity]).
 destruct (FetchSim.segment_sim _ _ (fun x H=>RegionABI.buffers_allow _ _ _ _ _ H) _ _ _ _ _ ks c Fit Apart
   Seg ltac:(intros xs E;rewrite Log in E;apply app_inv_head in E;now subst xs) Map W R PC) as (t & Run & End & IP).
 exists 18%nat,t;split;[|auto].
 eapply SeedAccess.enter;[| |now rewrite <-At|exact Run].
 - intros a bs [Eq|[]] j J;injection Eq as <- <-;rewrite Z.add_0_r.
   apply Bool.not_true_is_false;intro OK;cbn [policy RegionABI.buffers_policy State.writable] in OK.
   apply (Apart (slide+entry_pc+Z.of_nat j) ltac:(lia));now rewrite Bool.orb_true_iff,!RegionABI.between_spec in OK.
 - intros a bs [Eq|[]];injection Eq as <- <-;rewrite Z.add_0_r;split;[|exact Fit].
   exact (rd_image W R Map).
Qed.

Section Body.
Variables (slide:Z) (p:cursor).
Local Notation s:=(machine p).
Local Notation pt:=(regs s 7%nat).
Local Notation base:=(base_of s).
Local Notation origin:=(slide+entry_pc).
Local Notation checked:=(CursorRun.checked (permissions slide s) (policy s)).
Hypothesis P:placement slide s.
Hypothesis V:valid_inputs (slide+stage_pc) (pad_of s) s.
Hypothesis Img:LoopReady.loaded slide (mem s).
Hypothesis PC:ip p=origin.

Lemma staged : exists q,checked p q /\ StoreHistory.extends (region s) p q /\
 ip q=origin+54 /\ well_formed(machine q) /\ intact slide s (machine q) /\ regs(machine q) 4%nat=base /\
 RoundOperands.selected s base 31 (mem(machine q)).
Proof.
 pose proof (Img _ _ (or_introl eq_refl)) as Map.
 destruct (FirstStage.entry _ _ (carry p) P (proj1 V) Map) as (u & cf & Run & E).
 set (a:=Cursor (slide+stage_pc) u cf (log p++StageEntry.stores origin (top s) s)).
 assert (Call:segment origin symbol_bytes 18 p=Some a).
 { unfold segment;rewrite PC,Z.sub_diag,Run;unfold a;cbn [option_map finish absolute ScalarBytes.loc ScalarBytes.cf ScalarBytes.cpu_state].
   replace (origin+(stage_pc-entry_pc)) with (slide+stage_pc) by ring;reflexivity. }
 assert (Push:StoreHistory.extends (region s) p a).
 { exists (StageEntry.stores origin (top s) s);split;[reflexivity|split].
   - eapply Forall_impl;[|apply (StageEntry.stage_stack_stores _ _ _ E)];intros w H x X;right;apply H,X.
   - intro x;cbn [a machine];rewrite (StageEntry.stage_memory _ _ _ E);reflexivity. }
 pose proof (native_prefix _ _ _ _ P PC (proj1 V) Map Call Push) as Into.
 pose proof (maps _ _ _ _ P Img Push _ _ (or_intror(or_introl eq_refl))) as Code.
 pose proof (FirstStage.checked _ _ _ P V E) as Done.
 pose proof (LoopFrame.first _ _ _ P V E) as Frame.
 destruct (FirstStage.entry_inputs _ _ _ P E) as [Args Ext].
 set (stage:=slide+stage_pc) in *.
 destruct (S.run stage u) as [back v] eqn:Returned in Done,Frame.
 set (q:=Cursor back v None (log p++stage_stores slide s u)).
 exists q;split.
 - eapply (CursorRun.then_checked _ _ _ a);[exact Into|].
   intros ks c IP Rel;change (related u cf ks c) in Rel;change (State.rip c=Bits.w64 stage) in IP.
   pose proof (StageEntry.stage_words _ _ _ E) as W.
   assert (Load:Machine.core.theory.Program.loaded c stage StageRound.ObjectBytes.symbol_bytes).
   { exact (rd_image W Rel Code). }
   pose proof (FirstStage.stage_call _ _ _ _ _ _ _ (policy s) Args Ext ltac:(lia) V W Rel IP Load
     ltac:(intros x H;apply RegionABI.buffers_allow;right;unfold base_of,Program.staging,pad_of,top in *;
         pose proof (Z.mod_pos_bound (regs s 4%nat) 64 ltac:(lia));lia)) as Body.
   fold stage in Body;rewrite Returned in Body;destruct Body as (n & t & Steps & End & R).
   exists n,t;split;[exact Steps|split;[change (State.rip t=Bits.w64 back);rewrite <-End;symmetry;apply Basics.w64_idem|exact R]].
 - split.
   + exists (stage_stores slide s u);split;[reflexivity|split;[|apply (account _ _ _ _ _ Done)]].
     eapply Forall_impl;[|exact (FirstStage.writes _ _ _ _ _ Done)];intros w H x X;right;apply H,X.
   + exact (conj (at_continuation _ _ _ _ _ Done) (conj (returned_words _ _ _ _ _ Done)
       (conj Frame (conj (restored_rsp _ _ _ _ _ Done) (rows _ _ _ _ _ Done))))).
Qed.

Variables (B:Affine.point) (A:nat->Affine.point) (full:bool).
Hypothesis Tables:valid_tables s B A.
Hypothesis Mode:regs s 9%nat=bits full.

Lemma seed : exists q,checked p q /\ StoreHistory.extends (region s) p q /\ intact slide s (machine q) /\
 TopPair.ready slide s q /\ ip q=origin+768 /\ loose_xyz(TopPair.accumulator s q) /\
 seeded_xyz (TopPair.accumulator s q) (fun j=>operand_point s B A j 31 S.Odd).
Proof.
 destruct staged as (a & Into & Hist & At & WF & Frame & SP & Rows).
 pose proof (maps _ _ _ _ P Img Hist) as Code.
 pose proof (accumulator _ _ _ Frame) as Pt.
 destruct (FirstStage.seed _ _ _ (carry a) P WF Pt SP (Code _ _ (or_introl eq_refl)))
    as (u & ws & Run & Done).
 set(q:=Cursor (origin+768) u (carry a) (log a++ws)).
 assert (Seg:segment origin symbol_bytes (length Seed.code) a=Some q).
 { unfold segment;rewrite At;replace (origin+54-origin) with 54 by ring;unfold NativeSeed.run in Run;now rewrite Run. }
 assert (SeedH:StoreHistory.extends (SeedPath.region pt) a q).
 { exists ws;split;[reflexivity|split;[exact (NativeSeed.stores _ _ _ _ _ Done)|]].
   intros x;exact (f_equal (fun m=>m x) (NativeSeed.memory _ _ _ _ _ Done)). }
 pose proof (StoreHistory.lend _ (LoopFrame.writable s) _ _ (fun x X=>or_introl X) SeedH) as LocalH.
 pose proof (StoreHistory.lend _ _ _ _ (inner s) LocalH) as H.
 pose proof (LoopReady.after _ _ _ _ P Code LocalH) as After.
 assert (Next:intact slide s (machine q)).
 { eapply (LoopFrame.after _ _ _ _ P Frame);[|exact LocalH].
   intros r K;apply (NativeSeed.kept _ _ _ _ _ Done);cbv [live In] in K;intuition congruence. }
 assert (Ready:TopPair.ready slide s q).
 { constructor;[exact (NativeSeed.words _ _ _ _ _ Done)| |exact (accumulator _ _ _ Next)| |].
   - change (regs u 4%nat=base);now rewrite (NativeSeed.kept _ _ _ _ _ Done) by discriminate.
   - split;[apply After;left;reflexivity|intro k;apply After;destruct k;
       [do 3 right;left|do 4 right;left|do 4 right;left];reflexivity].
   - eapply RoundOperands.stable;[exact Rows|];intros x X;apply (StoreHistory.preserves _ _ _ SeedH).
     pose proof (LA.cache_point _ _ _ _ _ (ladder_placement _ _ _ (child_layout _ _ P))).
     unfold SeedPath.region,disjoint in *;lia. }
 destruct (SeedPoint.checked _ _ 31%nat _ _ base (machine a) u B A V Tables ltac:(lia)
    (fun i j I J=>Rows S.Odd i j I J) (NativeSeed.rows _ _ _ _ _ Done)) as [Bound [XYZ _]].
 exists q;split;[|exact (conj (StoreHistory.compose _ _ _ _ Hist H) (conj Next (conj Ready (conj eq_refl (conj Bound XYZ)))))].
 eapply (CursorRun.then_checked _ _ _ a);[exact Into|].
 eapply (LoopAccess.segment _ _ P _ _ _ _ _ (SeedAccess.seed _ _ P) At);[|exact (Code _ _ (or_introl eq_refl))|exact WF|exact Seg|exact LocalH|].
 - intros ks c Rel;split;rewrite (rd_reg _ _ _ _ WF Rel);assumption.
 - intros x X;apply RegionABI.buffers_allow,inner,X.
Qed.

Theorem returned : exists q,checked p q /\ StoreHistory.extends (region s) p q /\
 ip q=read_word (mem s) (top s) /\ regs(machine q) 4%nat=top s+8 /\
 (forall r,In r sysv_saved -> regs(machine q) r=regs s r) /\ well_formed(machine q) /\
 strict(LoopReady.point s q) /\ extended full (LoopReady.point s q)
   (fun j=>combination (ProofArithmetic.Radix.number 16 (digit_list s 1 j))
     (ProofArithmetic.Radix.number 16 (digit_list s 8 j)) B (A j)) /\
 (full=false ->zero_t(LoopReady.point s q)).
Proof.
 destruct seed as (a & Start & Hist & F & Ready & At & Bound & XYZ).
 destruct (TopPair.checked _ _ _ _ _ P V Tables Ready At Bound XYZ) as (b & High & Pair).
 pose proof (StoreHistory.lend _ _ _ _ (top_region s) (TopPair.history _ _ _ _ _ _ Pair)) as TH.
 assert (Frame:intact slide s (machine b)).
 { apply (LoopFrame.after _ _ _ _ P F);[|exact TH];intros r K;apply (TopPair.kept _ _ _ _ _ _ Pair).
   cbv [live In] in K;cbv [sysv_saved In];tauto. }
 pose proof (StoreHistory.compose _ _ _ _ Hist (StoreHistory.lend _ _ _ _ (inner s) TH)) as Before.
 destruct (LoopProduct.checked _ _ _ _ _ _ _ P V Tables Mode Frame (maps _ _ _ _ P Img Before) Pair) as [q Done].
 exists q;split.
 - eapply (CursorRun.then_checked _ _ _ a);[exact Start|];eapply (CursorRun.then_checked _ _ _ b).
   + intros ks c IP Rel;destruct (TopPairCore.simulate slide s (policy s) ks P
        (fun x H=>RegionABI.buffers_allow _ _ _ _ _ (inner s x (top_region s x H))) _ _ c Ready At (conj IP Rel) High)
        as (n & t & Run & End);exists n,t;exact (conj Run End).
   + apply (LoopProduct.physical _ _ _ _ _ _ _ Done);intros x X;apply RegionABI.buffers_allow,inner,X.
 - split;[eapply StoreHistory.compose;[exact Before|eapply StoreHistory.lend;[apply inner|exact (LoopProduct.stores _ _ _ _ _ _ _ Done)]]|].
   exact (conj (LoopProduct.target _ _ _ _ _ _ _ Done) (conj (LoopProduct.stack _ _ _ _ _ _ _ Done)
     (conj (LoopProduct.saved _ _ _ _ _ _ _ Done) (conj (LoopProduct.wf _ _ _ _ _ _ _ Done)
       (conj (LoopProduct.reduced _ _ _ _ _ _ _ Done) (conj (LoopProduct.value _ _ _ _ _ _ _ Done)
         (LoopProduct.omitted _ _ _ _ _ _ _ Done))))))).
Qed.
End Body.
