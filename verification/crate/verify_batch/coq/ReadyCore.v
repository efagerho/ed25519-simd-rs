(* Follow the key-table CALL, result publication and next policy call from
   the reached screening state. The same mask bank feeds every fragment. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions BlockAccess BlockWalk.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related.
From Machine Require sym.cursors.CursorPath sym.cursors.CursorProgram sym.cursors.StateView.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require LinkedCore ScalarCall TableUnwind ReadyDispatch DispatchBounds HashCallCore PublishAccess DispatchAccess.

Import ListNotations. Local Open Scope Z_scope.
Module C:=CursorProgram.
Section Route.
Context {window:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias pc:Z) (text:list Z) (e:cpu).
Hypotheses (adm:admissible pol bias pc text e) (live:(0<Scatter.count e)%nat).
Local Notation allowed:=(Return.writable e).
Local Notation policy:=(Return.store_policy e).
Local Notation imgs:=(LinkedCore.images pol bias pc text).
Let permits x:=proj2(Return.store_policy_spec e x).
Let placed:=LinkedCore.placed _ _ _ _ _ adm live.
Local Ltac common := right;eexists;split;[reflexivity|apply BatchScalar.in_common].
Local Ltac segment := apply (C.segment_procedure e allowed policy imgs permits placed);common.
Local Ltac masked := intros p ks q out Run;exact (C.masked_count _ _ _ _ _ _ _ _ _ Run).

Lemma outputs : C.counted_masks e allowed policy (5+(1+(3+1))) (PrepareOutputs.execute bias).
Proof.
 unfold PrepareOutputs.execute;apply C.masks_then;[masked|].
 apply C.scalar_then;[segment|];apply C.masks_then;[masked|apply C.counted_keep;segment].
Qed.

Lemma publish caller table tb p ks back : LoadedImage.environment pol bias e ->
 TableUnwind.returned pol bias e caller table ->
 bind (PrepareOutputs.execute bias table tb) (fun '(a,k)=>option_map (fun q=>(q,k)) (PreparedReturn.execute bias a))=Some(p,ks) ->
 accounted e allowed p -> cursor_at e table tb back ->
 exists prepared,Machine.core.Access.run (PublishAccess.permissions bias (BatchScalar.common_top pol e)) policy 20 back=Some prepared /\
 cursor_at e p ks prepared.
Proof.
 intros Site Data Rest Paid At.
 assert (Suffix:C.fixed e allowed policy (10+10) table tb p ks).
 { eapply (C.masks_then _ _ _ 10 10);[exact outputs|apply C.counted_keep;segment|exact Rest]. }
 destruct (C.fixed_native _ _ _ _ _ _ _ _ Suffix back At (proj1 Paid)) as (prepared & Raw & End).
 set (images:=[(PrepareChunk.CommonBytes.address,PrepareChunk.CommonBytes.symbol_bytes)]%list).
 assert (Member:forall a bs,In (a,bs) images -> In (a,bs) (LoadedImage.children pol)).
 { intros a bs [Eq|[]];injection Eq as <- <-;apply BatchScalar.in_common. }
 destruct (Return.stack_ok _ (Return.caller_buffers _ (LoadedImage.site_placement Site))) as [[L H] _].
 pose proof (proj1(LoadedImage.symbols _ _ _ _ (LoadedImage.site_image Site) _ _ (BatchScalar.in_common pol))) as Fit.
 assert (Args:State.rip back=Bits.w64(bias+PrepareChunk.CommonBytes.address+185) /\
   State.reg back State.RSP=BatchScalar.common_top pol e-104).
 { split;[rewrite (proj1 At);f_equal;exact (TableUnwind.pc _ _ _ _ _ Data)|].
   rewrite (rd_reg _ _ _ _ (proj1(proj2 At)) (proj2(proj2(proj2 At))) State.RSP).
   change (regs(machine table) 4%nat=BatchScalar.common_top pol e-104);rewrite (TableUnwind.stack _ _ _ _ _ Data).
   unfold TableEntry.frame;ring. }
 exists prepared;split;[|exact End].
 exact (proj1 (PublishAccess.returned bias (BatchScalar.common_top pol e) policy
   (LinkedCore.readonly_images _ _ _ Site _ Member) Fit ltac:(unfold BatchScalar.common_top,Rows.frame,Return.sp in *;destruct pol;lia)
   back prepared (LinkedCore.current_images _ _ _ Site _ _ _ _ Member At) Args Raw)).
Qed.

Definition dispatch_permissions:=match pol with
 | Equations.Zip215=>DispatchAccess.hash_permissions (bias+pc) text (Rows.frame e) end.
Definition dispatch_ticks:=match pol with Equations.Zip215=>12%nat end.

Lemma send p ks q bank s : Image.matches pc (destination pol) text -> HashEntry.bound pc text ->
 LoadedImage.environment pol bias e -> PreparedReturn.result pol bias (bias+pc) e p ->
 ReadyDispatch.execute pol bias pc text p ks=Some(q,bank) -> accounted e allowed q ->
 cursor_at e p ks s -> exists t,Machine.core.Access.run dispatch_permissions policy dispatch_ticks s=Some t /\ cursor_at e q bank t.
Proof.
 intros Shape Code Site Prep Go Paid At;unfold dispatch_permissions,dispatch_ticks;destruct pol;cbn [ReadyDispatch.execute] in Go.
 - refine (HashCallCore.sent _ _ _ _ _ _ _ _ _ _ adm live Shape Code (PreparedReturn.pc _ _ _ _ _ Prep)
     (PreparedReturn.success _ _ _ _ _ Prep) _ Go Paid At).
   rewrite (PreparedReturn.stack _ _ _ _ _ Prep);unfold BatchScalar.common_top;ring.
Qed.

(* Follow the caller's argument setup and CALL into the first field pass.
   On a live window the destination already contains eight identity entries
   before any data load from the points or the incoming table bytes. *)
Definition table_permissions:=Permissions.join (BlockAccess.text_only (bias+TableEntry.site) PrepareChunk.CommonBytes.symbol_bytes)
 (IdentityAccess.permissions bias).

Lemma table_call before p ks s : LoadedImage.environment pol bias e -> (bias+DecoderFrame.origin) mod 64=0 ->
 EligibleLanes.post pol bias e before p -> regs(machine p) 14%nat<>0 -> cursor_at e p ks s ->
 exists table tb,TableUnwind.observe bias p ks=Some(table,tb) /\ TableUnwind.returned pol bias e p table /\ exists initialized,
 Machine.core.Access.run table_permissions policy (4+IdentityAccess.ticks) s=Some initialized /\
 NativeTable.center (TableEntry.tables e) (State.byte initialized) /\
 exists n back,Machine.core.Access.run (KeyTable.NativeBuilder.permissions bias (TableEntry.frame pol e)
    (TableEntry.point e) (TableEntry.tables e)) policy n initialized=Some back /\ cursor_at e table tb back.
Proof.
 intros Site Al Screen Live Start.
 destruct (TableUnwind.checked_call _ _ _ _ _ ks Site Al Screen Live)
   as (table & tb & Built & Data & callee & Call & Args & Builder).
 destruct (LinkedCore.segment _ _ _ Site _ _ _ _ _ _ _ (BatchScalar.in_common pol) Start
   (TableEntry.writes _ _ _ _ _ Args) Call) as (at_builder & To & At & _ & _ & R).
 assert (Checked:Machine.core.Access.run (BlockAccess.text_only (bias+TableEntry.site) PrepareChunk.CommonBytes.symbol_bytes)
   policy 4 s=Some at_builder).
 { eapply (LinkedCore.checked_block _ _ _ Site _ _ _ 161 4 (fun _=>True) _ _ _ _ (BatchScalar.in_common pol)).
   - apply BlockAccess.text_executable.
   - BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor.
   - exact Start.
   - rewrite (EligibleLanes.destination _ _ _ _ _ Screen);unfold EligibleLanes.next.
     now rewrite (proj2 (Z.eqb_neq _ _) Live).
   - exact I.
   - exact To. }
 destruct (Builder at_builder At R) as (initialized & Prefix & Centers & n & back & Body & Ret & End).
 exists table,tb;split;[exact Built|split;[exact Data|]]. exists initialized;split;[eapply Permissions.run_join;eassumption|split].
 - destruct (TableEntry.arguments _ _ _ _ _ Args) as [_ [_ [SI _]]].
   change (NativeTable.center (regs(machine callee) 6%nat) (State.byte initialized)) in Centers;now rewrite SI in Centers.
 - destruct (TableEntry.arguments _ _ _ _ _ Args) as [SP [DI [SI _]]].
   change (Machine.core.Access.run (KeyTable.NativeBuilder.permissions bias (regs(machine callee) 4%nat)
     (regs(machine callee) 7%nat) (regs(machine callee) 6%nat)) policy n initialized=Some back) in Body.
   rewrite SP,DI,SI in Body. exists n,back;exact (conj Body (conj Ret (conj (TableUnwind.words _ _ _ _ _ Data) (conj (TableUnwind.writes _ _ _ _ _ Data) End)))).
Qed.

Definition permissions:=Permissions.join table_permissions
 (Permissions.join (KeyTable.NativeBuilder.permissions bias (TableEntry.frame pol e) (TableEntry.point e) (TableEntry.tables e))
 (Permissions.join (Permissions.join (PublishAccess.permissions bias (BatchScalar.common_top pol e)) dispatch_permissions)
   (@HashCallCore.publication_permissions window pol bias pc text e (fun _=>true)))).

Theorem window_done scalar d t s : Image.matches pc (destination pol) text -> DispatchBounds.bound pc text -> ScoreSetup.bound pol pc text -> (0<BatchWindow.remaining e)%nat -> (bias+DecoderFrame.origin) mod 64=0 ->
 ScalarInputs.recoded e (machine scalar) -> BatchDecode.entry pol bias e d -> BatchDecode.handoff pol e scalar d ->
 EligibleLanes.checked_trace pol bias e d t ->
 EligibilityFrame.context pol bias (bias+pc) e (EligibleLanes.stopped t) ->
 regs(machine(EligibleLanes.stopped t)) 14%nat<>0 ->
 cursor_at e (EligibleLanes.stopped t) (EligibleLanes.masks t) s ->
 exists n u,Machine.core.Access.run permissions policy n s=Some u /\ WindowRun.finished pol bias pc e u.
Proof.
 intros Shape Code Scorer N Al Digits Entry Handoff Check Frame Live Start.
 destruct(batch_inputs _ _ _ _ _ adm live) as [P [_ [[Range Sep] _]]].
 pose (site:=LoadedImage.Environment P (callee_image _ _ _ _ _ adm live)).
 destruct (ReadyDispatch.from_screen _ _ _ _ _ _ _ _ (proj1 Code) site Al Range (entry_text _ _ _ _ _ adm)
   Sep Digits Entry Handoff Check Frame Live) as (p & ks & q & bank & Prep & Done & Go & Reached & Child).
 destruct (table_call _ _ _ _ site Al (proj2 Check) Live Start)
   as (table & tb & Built & Data & initialized & Prefix & _ & n & back & Body & Returned).
 pose proof Prep as Rest. unfold PreparedReturn.observe,PrepareOutputs.observe in Rest.
 rewrite Built in Rest;cbn [bind] in Rest.
 destruct (publish _ _ _ _ _ _ site Data Rest (PreparedReturn.writes _ _ _ _ _ Done) Returned)
   as (prepared & Finish & Cur).
 destruct (send _ _ _ _ _ Shape (proj1 Code) site Done Go (ReadyDispatch.writes _ _ _ _ Reached) Cur)
   as (called & Dispatch & Cursor).
 pose proof (Permissions.run_join _ _ _ _ _ _ _ _ Finish Dispatch) as FromTable.
 unfold permissions,dispatch_permissions in *;destruct pol.
 - destruct (proj1 (EligibleLanes.live_branch _ _ _ _ _ (proj2 Check)) Live) as [j [J On]].
   assert (Active:HashLayout.active Equations.Zip215 e) by (exists j;split;[exact J|now apply HashLayout.candidate]).
   pose proof (HashLayout.zip_flags _ _ _ _ Done) as Flags.
   destruct (HashCallCore.after_prefix _ _ _ _ _ adm N _ _ _ p _ _ _ FromTable Shape Code Scorer (ScoreInputs.zip _ _ _ _ Done)
     Active (PreparedReturn.encodings _ _ _ _ _ Done) Flags Child Cursor) as (m & final & Checked & End).
   eexists;exists final;split;[|exact End].
   eapply Permissions.run_join;[exact Prefix|];eapply Permissions.run_join;[exact Body|].
   specialize (Checked _ Flags).
   eapply Permissions.run_weaken_permissions;[| |exact Checked].
   + intros x X;exact X.
   + intros x X;apply Bool.orb_true_iff in X as [X|X];apply Bool.orb_true_iff;[now left|right].
     apply Bool.orb_true_iff in X as [X|X];apply Bool.orb_true_iff;[left;exact (HashAccess.all_messages _ _ _ _ X)|now right].
Qed.
End Route.
