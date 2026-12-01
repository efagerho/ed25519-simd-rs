From Ed25519Simd.VerifyBatch Require RejectedPath.
(* Follow both decoder setups from the reached decoder entry. All calls,
   mask transfers and vector instructions run under the caller's policy. *)
From Coq Require Import ZArith List Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds
  sym.cursors.ScalarWords sym.cursors.WordSemantics sym.regions.MemoryGeometry.
From Curve25519 Require Radix51 Field.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions Basics BlockWalk.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related.
From Machine Require sym.cursors.CursorProgram.
From Ed25519Simd.Decode Require DecoderBytes HelperBytes NativeProduct.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require LinkedCore ScalarCall BatchWindow BatchDecode DecoderUnpack DecoderSave
 KeySquare DecoderProduct DecoderFrame DecoderInputAccess DecoderSquareCore DecoderSetupCore SetupTail PairedSetup PowerReturn PowerWrites DecoderPower DecoderPairCore DecoderRootCore RootTest RootDecision Selection ReadyCore.
Import ListNotations. Local Open Scope Z_scope.

Definition power_result {iteration:BatchWindow.t} pol bias e back :=
 State.rip back=Bits.w64 (DecoderPower.return_pc bias) /\
 @PowerWrites.stored_powers iteration pol e (State.byte back) /\
 Machine.core.Access.step (PowerCall.reload_permissions bias) (Return.store_policy e) back=Some (PowerCall.reloaded bias back).

Section Pair.
Context {iteration:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias pc:Z) (text:list Z) (e:cpu).
Hypotheses (adm:admissible pol bias pc text e) (live:(0<Scatter.count e)%nat).
Local Notation policy := (Return.store_policy e).
Let site : LoadedImage.environment pol bias e :=
 LoadedImage.Environment (proj1 (batch_inputs _ _ _ _ _ adm live)) (callee_image _ _ _ _ _ adm live).
Hypothesis aligned : (bias+DecoderFrame.origin) mod 64=0.

Local Notation GRun:=Machine.core.Access.run.
Local Notation point_permissions make sig:=(make bias (BatchDecode.point e sig) (KeySquare.link_slot pol e)).
Definition phases:=BatchDecode.copy_permissions bias e::PowerReturn.permissions pol bias e::
 DecoderSetupAccess.pair_phases bias (BatchDecode.source e false) (BatchDecode.source e true)
 (BatchDecode.point e false) (BatchDecode.point e true) (KeySquare.link_slot pol e).
Local Notation permitted:=(Permissions.union phases).
Local Ltac allow_phase R :=
 lazymatch type of R with GRun ?p _ _ _=Some _ =>
   eapply (Permissions.run_member phases p);[cbn [phases DecoderSetupAccess.pair_phases In];tauto|exact R] end.

Definition encoded_words signature t:=State.rip t=Bits.w64(bias+DecoderFrame.origin+355) /\
 forall j w,(j<8)%nat -> (w<4)%nat ->
 State.lane t (DecoderWords.result_reg w) j=
 ByteRanges.read_word (mem e) (ScalarInputs.encoding_ptr e j signature+8*Z.of_nat w).

Lemma transpose signature p ks s : BatchDecode.setup signature pol bias e p -> cursor_at e p ks s ->
 exists q t,BatchDecode.transpose bias p=Some q /\
 GRun (DecoderInputAccess.encoding bias (BatchDecode.source e signature)) policy 16 s=Some t /\ encoded_words signature t /\
 (State.reg t State.RDI=BatchDecode.point e signature /\ State.reg t State.RSP=KeySquare.link_slot pol e) /\ cursor_at e q ks t.
Proof.
 intros Start At;destruct (BatchDecode.from_setup signature _ _ _ _ site aligned Start) as (q & Load & [PC [Paid [Words _]]] & _ & _ & Registers).
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (BatchDecode.decode_in pol) At Paid Load) as (t & Raw & Cur).
 exists q,t;split;[exact Load|split].
 2:{ split;[|split;[|exact Cur]];destruct Cur as [IP [WF [_ R]]].
     - split;[now rewrite IP,PC|]. intros j w J W;rewrite (rd_vec _ _ _ _ WF R _ j J);apply Words;assumption.
     - destruct Start as [_ [_ [SP [_ [_ [DI _]]]]]];split;rewrite (rd_reg _ _ _ _ WF R),Registers;assumption. }
 pose proof (LoadedImage.site_image site) as I.
 destruct (proj1 (LoadedImage.symbols _ _ _ _ I _ _ (BatchDecode.decode_in pol))) as [Lo Hi].
 change (bias+DecoderBytes.address+2984<=2^64) in Hi.
 eapply (LinkedCore.checked_block _ _ _ site _ _ _ 244 _ _ _ _ _ _ (BatchDecode.decode_in pol)).
 - apply DecoderInputAccess.fetch.
 - apply DecoderInputAccess.transpose.
   + destruct (Return.scratch_ok _ (Return.caller_buffers _ (LoadedImage.site_placement site))) as [[L H] _].
     unfold fits64,BatchDecode.source,BatchDecode.source_offset;destruct signature;lia.
   + unfold fits64,DecoderInputAccess.indices,DecoderInputAccess.base;lia.
 - exact At.
 - exact (proj1 Start).
 - destruct At as [_ [W [_ R]]];rewrite (rd_reg _ _ _ _ W R);exact (BatchDecode.caller_source _ _ _ _ _ (BatchDecode.environment _ _ _ _ _ Start)).
 - exact Raw.
Qed.

Local Notation square_permissions signature:=(DecoderSquareAccess.permissions bias
 (BatchDecode.point e signature) (KeySquare.link_slot pol e)).
Definition squared_y signature t:=State.rip t=Bits.w64(bias+DecoderFrame.origin+509) /\
 forall j,(j<8)%nat -> let y:=BatchDecode.original_encoding signature e j mod 2^255 in
 Field.represents (Radix51.limbs (fun i=>State.lane t i j)) (y*y).

Lemma setup_after_words signature p q ks s r : BatchDecode.transpose bias p=Some q ->
 cursor_at e q ks s -> encoded_words signature s ->
 (State.reg s State.RDI=BatchDecode.point e signature /\ State.reg s State.RSP=KeySquare.link_slot pol e) ->
 SetupTail.input_setup bias p ks=Some r -> SetupTail.post signature pol bias e r ->
 exists sq,GRun (square_permissions signature) policy DecoderSquareAccess.ticks s=Some sq /\
 squared_y signature sq /\ exists t,
 GRun (point_permissions DecoderSetupAccess.permissions signature) policy DecoderSetupAccess.ticks sq=Some t /\
 cursor_at e (SetupTail.in_decoder r) (SetupTail.masks r) t.
Proof.
 intros Load At [PC _] [DI SP] Run [Square Done];unfold SetupTail.input_setup in Run.
 destruct (KeySquare.square_input bias p ks) as [[q0 k]|] eqn:Trace;[|discriminate];cbn [bind] in Run.
 destruct (SetupTail.finish_setup bias q0) as [last|] eqn:F;[|discriminate];injection Run as <-.
 cbn [SetupTail.after_square SetupTail.in_decoder SetupTail.masks] in Square,Done|-*.
 destruct (DecoderSquareCore.square _ _ _ site signature _ _ _ _ _ _ Load Trace (proj1(proj1(proj2 Square))) At PC DI SP)
   as (sq & Body & AtSq).
 exists sq;split;[exact Body|split].
 - destruct AtSq as [IP [WF [_ R]]];destruct Square as [Exit [_ [_ [_ Rows]]]];split;[now rewrite IP,Exit|].
   intros j J;destruct (Rows j J) as [_ [Value _]];erewrite Radix51.limbs_ext;[exact Value|].
   intros i _;apply (rd_vec _ _ _ _ WF R _ _ J).
 - exact (DecoderSetupCore.from_square pol bias e signature site _ _ _ _ Square F AtSq).
Qed.

Lemma through_setup p bank s : BatchDecode.entry pol bias e p -> cursor_at e p bank s ->
 exists r,PairedSetup.observe_pair bias p bank=Some r /\ PairedSetup.paired pol bias e r /\
 exists t,GRun permitted policy DecoderSetupAccess.pair_ticks s=Some t /\
 cursor_at e (SetupTail.in_decoder (PairedSetup.signature_r r)) (SetupTail.masks (PairedSetup.signature_r r)) t.
Proof.
 intros Entry Initial.
 destruct (BatchDecode.from_decoder _ _ _ _ site Entry) as [start [Inner Setup]].
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (BatchDecode.decode_in pol) Initial (proj1(proj2 Setup)) Inner)
   as (s1 & Raw & At1).
 assert (Enter:GRun (DecoderInputAccess.entry bias) policy 15 s=Some s1).
 { eapply (LinkedCore.checked_block _ _ _ site _ _ _ 0 _ (fun _=>True) _ _ _ _ (BatchDecode.decode_in pol)).
   - apply DecoderInputAccess.fetch.
   - apply DecoderInputAccess.prologue.
     destruct (proj1(LoadedImage.symbols _ _ _ _ (LoadedImage.site_image site) _ _ (BatchDecode.helper_in pol))) as [L H].
     assert (0xde0+32<=Z.of_nat(length Decode.HelperBytes.symbol_bytes)) by (vm_compute;discriminate).
     unfold fits64,DecoderInputAccess.field;lia.
   - exact Initial.
   - rewrite Z.add_0_r;exact (proj1 Entry).
   - exact I.
   - exact Raw. }
 destruct (transpose false _ _ _ Setup At1) as (q & first & Load & Words & KeyWords & KeyArgs & AtWords).
 destruct (SetupTail.from_setup false _ _ _ _ bank site aligned Setup) as [a [A PostA]].
 destruct (setup_after_words _ _ _ _ _ _ Load AtWords KeyWords KeyArgs A PostA) as (sq & Square & _ & s2 & Key & At2).
 destruct (PairedSetup.switch _ _ _ _ site (proj2 PostA)) as [next [Switch [Next _]]].
 destruct (DecoderSetupCore.switch _ _ _ site _ _ _ _ (proj2 PostA) Switch (proj1(proj2 Next)) At2)
   as (s3 & Select & At3).
 destruct (SetupTail.from_setup true _ _ _ _ (SetupTail.masks a) site aligned Next) as [b [B PostB]].
 destruct (transpose true _ _ _ Next At3) as (second & chunk & Read & Rows & RWords & RArgs & AtRows).
 destruct (setup_after_words _ _ _ _ _ _ Read AtRows RWords RArgs B PostB) as (rq & SecondSquare & _ & s4 & Sig & At4).
 exists (PairedSetup.Chunks a b);split.
 - unfold PairedSetup.observe_pair,SetupTail.observe;rewrite Inner;cbn [bind];rewrite A;cbn [bind];
   rewrite Switch;cbn [bind];now rewrite B.
 - split;[exact (conj PostA PostB)|]. exists s4;split;[|exact At4].
   unfold DecoderSetupAccess.pair_ticks.
   eapply Permissions.run_append;[allow_phase Enter|];eapply Permissions.run_append;[allow_phase Words|].
   eapply Permissions.run_append;[allow_phase Square|];eapply Permissions.run_append;[allow_phase Key|].
   eapply Permissions.run_append;[allow_phase Select|];eapply Permissions.run_append;[allow_phase Rows|].
   eapply Permissions.run_append;[allow_phase SecondSquare|allow_phase Sig].
Qed.

Theorem from_decoder p bank s : BatchDecode.entry pol bias e p -> cursor_at e p bank s ->
 exists r,PowerWrites.observe pol bias e p bank=Some r /\
 exists n back,GRun permitted policy n s=Some back /\
 cursor_at e (RegionCursor.resumed(PowerWrites.after_power r)) (PowerWrites.return_masks r) back /\
 power_result pol bias e back.
Proof.
 intros Entry At;destruct (through_setup _ _ _ Entry At) as [pair [Pair [[Key Sig] To]]].
 destruct To as (setup & Setup & AtSetup).
 destruct (DecoderPower.from_setup _ _ _ _ site (proj2 Sig)) as [pwr [Call [Pwr _]]].
 destruct (DecoderSetupCore.power_call _ _ _ site _ _ _ _ (proj2 Sig) Call (proj1(proj2 Pwr)) AtSetup)
   as (child & Enter & AtChild).
 destruct (PowerWrites.from_decoder _ _ _ _ bank site aligned Entry (proj1(proj2 At))) as [r [Seen [Args [Cert Values]]]].
 pose proof Seen as Route;unfold PowerWrites.observe,DecoderPower.observe in Route.
 rewrite Pair in Route;cbn [bind] in Route;rewrite Call in Route;cbn [option_map bind DecoderPower.exponent_entry] in Route.
 destruct (PowerWrites.execute pol bias e pwr) as [last|] eqn:Pow;[|discriminate];injection Route as <-.
 destruct (PowerReturn.from_entry _ _ _ _ _ _ _ site Pwr Pow Cert AtChild) as [m [back [Body AtBack]]].
 exists (PowerWrites.Checkpoints (DecoderPower.Trace pair pwr) last);split;[exact Seen|].
 exists (DecoderSetupAccess.pair_ticks+(5+m))%nat,back;split.
 { eapply Permissions.run_append;[exact Setup|];eapply Permissions.run_append;[allow_phase Enter|allow_phase Body]. }
 split;[exact AtBack|].
 split;[rewrite (proj1 AtBack);f_equal;exact (proj1(proj2(proj2 Cert)))|split].
 - exact (PowerReturn.stored _ _ _ _ _ AtBack Values).
 - apply (PowerReturn.reload _ _ _ _ _ _ _ site Cert AtBack).
Qed.
(* One checked run on the original scalar-return state includes both complete
   decoder setups and the paired exponentiation through its physical RET. *)
Theorem from_scalar scalar d bank t : BatchDecode.guarded_enter bias e scalar d ->
 BatchDecode.entry pol bias e d -> cursor_at e scalar bank t ->
 exists r,PowerWrites.observe pol bias e d bank=Some r /\ exists n back,
 GRun permitted policy n t=Some back /\
 cursor_at e (RegionCursor.resumed(PowerWrites.after_power r)) (PowerWrites.return_masks r) back /\
 power_result pol bias e back.
Proof.
 intros Enter Entry At;destruct (Enter bank t At) as (v & Copies & D).
 destruct (from_decoder d bank v Entry D) as (r & Seen & n & back & Run & Post).
 exists r;split;[exact Seen|exists (88+n)%nat,back;split;[|exact Post]].
 eapply Permissions.run_append;[allow_phase Copies|exact Run].
Qed.

Definition root_result s:=forall j,(j<8)%nat ->
 let uv:=Decompression.integer_uv (BatchDecode.original_encoding false e j mod 2^255) in
 let x:=uv^Pow2Spec.exponent in
 Field.represents (Radix51.limbs (fun i=>State.lane s i j)) (x*x*uv).

Theorem to_comparison scalar d bank t : BatchDecode.guarded_enter bias e scalar d ->
 BatchDecode.entry pol bias e d -> cursor_at e scalar bank t ->
 exists trace,RootTest.observe pol bias e d bank=Some trace /\ RootTest.post pol bias e trace /\ exists n cmp,
 GRun (Permissions.join permitted (DecoderRootCore.permissions pol bias e false)) policy n t=Some cmp /\
 cursor_at e (RootTest.at_test trace) (PowerWrites.return_masks(RootTest.power trace)) cmp /\ root_result cmp.
Proof.
 intros Go Entry Initial;destruct (Go bank t Initial) as (v & _ & D).
 destruct (from_scalar _ _ _ _ Go Entry Initial) as (r & Power & n & back & Run & Back & Values).
 destruct (RootTest.from_decoder _ _ _ _ bank site aligned Entry (proj1(proj2 D))) as (trace & Observed & Facts).
 destruct (RootTest.observed_steps _ _ _ _ _ _ Observed) as [Same [Enter Test]].
 rewrite Power in Same;injection Same as ->.
 pose proof (RootTest.finish_arguments _ _ _ _ Facts) as Args.
 pose proof (RootTest.power_result _ _ _ _ Facts) as [_ [Cert _]].
 destruct (DecoderRootCore.resume _ _ _ site _ _ _ _ (proj1(proj2(proj2 Cert))) Enter (proj1(proj2 Args)) Back)
   as (key & Resumed & AtKey).
 destruct (DecoderRootCore.comparison _ _ _ site false _ _ _ _ Args Test
   (proj1(proj2(RootTest.root_product _ _ _ _ Facts))) AtKey) as (cmp & Tested & AtCmp).
 exists trace;split;[exact Observed|split;[exact Facts|exists ((n+9)+DecoderRootAccess.test_ticks)%nat,cmp;split]].
 - eapply Permissions.run_join;[eapply Permissions.run_append;[exact Run|allow_phase Resumed]|exact Tested].
 - split;[exact AtCmp|];intros j J.
   destruct (RootTest.root_test _ _ _ _ Facts j J) as [_ [_ Value]].
   erewrite Radix51.limbs_ext;[exact Value|intros;apply (rd_vec _ _ _ _ (proj1(proj2 AtCmp)) (proj2(proj2(proj2 AtCmp))) _ j J)].
Qed.

Definition key_permissions:=Permissions.join (Permissions.join permitted (DecoderRootCore.permissions pol bias e false))
 (DecoderRootAccess.comparisons bias (BatchDecode.point e false)).

Theorem key_mask scalar d bank t : BatchDecode.guarded_enter bias e scalar d ->
 BatchDecode.entry pol bias e d -> cursor_at e scalar bank t ->
 exists trace,Selection.observe pol bias e d bank=Some trace /\ exists n s,
 GRun key_permissions policy n t=Some s /\ cursor_at e (Selection.selection trace) (Selection.masks trace) s /\
 0<=State.reg s State.R10<256 /\ forall j,(j<8)%nat ->
 (Z.testbit (State.reg s State.R10) (Z.of_nat j)=true <-> RootDecision.decodable e j).
Proof.
 intros Go Entry At;destruct (to_comparison _ _ _ _ Go Entry At) as (r & Root & Facts & n & cmp & Checked & AtCmp & _).
 destruct (RootTest.root_product _ _ _ _ Facts) as [PC [Paid [WF [Regs [_ [Constants _]]]]]].
 destruct (RootTest.finish_arguments _ _ _ _ Facts) as [_ [_ [_ [_ [Ptr _]]]]].
 assert (DI:regs(machine(RootTest.at_test r)) 7%nat=BatchDecode.point e false) by (rewrite Regs by discriminate;exact Ptr).
 destruct (RootAccept.checked false pol bias e (RootTest.at_test r) (Selection.incoming r) site PC Paid DI
   (fun j=>Constants 1%nat j ltac:(lia))) as (q & k & Select & IP & Safe & _ & _ & _ & _ & _ & Range & Bits).
 destruct (DecoderRootCore.decision _ _ _ site false _ _ _ _ _ Select Safe PC DI AtCmp) as (s & Decided & Cur).
 exists (Selection.Trace r q k);split;[unfold Selection.observe;rewrite Root;cbn [bind];now rewrite Select|].
 exists (n+19)%nat,s;split;[exact (Permissions.run_join _ _ _ _ _ _ _ _ Checked Decided)|split;[exact Cur|]].
 rewrite (rd_reg _ _ _ _ (proj1(proj2 Cur)) (proj2(proj2(proj2 Cur))) State.R10).
 split;[exact Range|].
 intros j J;change (Z.testbit (regs(machine q) 10%nat) (Z.of_nat j)=true <-> RootDecision.decodable e j).
 rewrite (proj1(Bits j J));exact (RootDecision.bits _ _ _ _ Facts j J).
Qed.

Definition decoder_permissions:=Permissions.join key_permissions (Permissions.union (DecoderPairCore.phases pol bias e)).

Theorem decoded_masks scalar d bank t : BatchDecode.guarded_enter bias e scalar d -> BatchDecode.entry pol bias e d ->
 cursor_at e scalar bank t -> exists r,DecoderReturn.observe pol bias e d bank=Some r /\
 exists n s,GRun decoder_permissions policy n t=Some s /\ cursor_at e (DecoderReturn.returned r) (DecoderReturn.result_masks r) s /\
 forall j,(j<8)%nat -> (Z.testbit (State.reg s State.RAX) (Z.of_nat j)=true <-> RootDecision.decodes false e j) /\
 (Z.testbit (State.reg s State.RAX) (8+Z.of_nat j)=true <-> RootDecision.decodes true e j).
Proof.
 intros Go Entry At;destruct (Go bank t At) as (v & _ & D).
 destruct (DecoderReturn.from_decoder _ _ _ _ bank site aligned Entry (proj1(proj2 D))) as (r & Seen & Post).
 exists r;split;[exact Seen|].
 destruct (key_mask _ _ _ _ Go Entry At) as (decision & Observed & n & v0 & Checked & Cur & _).
 destruct (DecoderPairCore.from_key _ _ _ site _ _ _ _ _ Observed Seen Post Cur) as (s & Body & End).
 exists (n+DecoderPairCore.ticks)%nat,s;split;[eapply Permissions.run_join;eassumption|split;[exact End|]].
 intros j J;rewrite (rd_reg _ _ _ _ (proj1(proj2 End)) (proj2(proj2(proj2 End))) State.RAX).
 split;[exact (DecoderReturn.key_bit _ _ _ _ _ Post j J)|exact (DecoderReturn.signature_bit _ _ _ _ _ Post j J)].
Qed.

Definition screened_permissions:=Permissions.join (Permissions.join decoder_permissions (DecoderPairCore.branch_permissions bias))
 (RejectedPath.permissions pol bias pc text e).

Lemma window_done scalar bank t d trace : Image.matches pc (destination pol) text -> DispatchBounds.bound pc text -> ScoreSetup.bound pol pc text -> (0<BatchWindow.remaining e)%nat ->
 ScalarInputs.recoded e (machine scalar) -> BatchDecode.handoff pol e scalar d ->
 EligibilityFrame.context pol bias (bias+pc) e (EligibleLanes.stopped trace) -> cursor_at e scalar bank t ->
 regs(machine scalar) 0%nat mod 2^32<>0 ->
 BatchDecode.guarded_enter bias e scalar d -> BatchDecode.entry pol bias e d ->
 EligibleLanes.observe pol bias e d bank=Some trace -> EligibleLanes.checked_trace pol bias e d trace ->
 (regs(machine(EligibleLanes.stopped trace)) 14%nat=0 -> exists edge,
   RejectedPath.guarded pol bias pc text e (EligibleLanes.stopped trace) edge /\
   @RejectExecution.post iteration (bias+pc) e edge) ->
 exists n u,GRun (Permissions.join screened_permissions (ReadyCore.permissions pol bias pc text e)) policy n t=Some u /\
 (regs(machine(EligibleLanes.stopped trace)) 14%nat=0 -> GRun screened_permissions policy n t=Some u) /\
 WindowRun.finished pol bias pc e u.
Proof.
 intros Shape Code Scorer N Digits Handoff Frame At Valid Run Entry Seen [Post Screen] Reject.
 unfold EligibleLanes.observe in Seen.
 destruct (DecoderReturn.observe pol bias e d bank) as [r'|] eqn:Decoded;[|discriminate];cbn [bind] in Seen.
 destruct (EligibleLanes.execute bias (DecoderReturn.returned r')) as [stop|] eqn:Branch;[|discriminate].
 injection Seen as <-;cbn [EligibleLanes.decoded EligibleLanes.stopped] in Post,Screen,Reject.
 destruct (decoded_masks _ _ _ _ Run Entry At) as (r & SeenReturn & n & out & Checked & Cursor & _).
 rewrite Decoded in SeenReturn;injection SeenReturn as <-.
 destruct (DecoderPairCore.eligible _ _ _ site _ _ _ _ Post Branch (EligibleLanes.writes _ _ _ _ _ Screen) Cursor) as (next & Six & Reached).
 pose proof (Permissions.run_join _ _ _ _ _ _ _ _ Checked Six) as ToBranch.
 destruct (Z.eq_dec (regs(machine stop) 14%nat) 0) as [Zero|Active].
 - destruct (Reject Zero) as (edge & Exit & Result);destruct (Exit _ _ _ Shape Reached) as (m & u & Return & End).
   pose proof (Permissions.run_join _ _ _ _ _ _ _ _ ToBranch Return) as Full.
   exists ((n+6)+m)%nat,u;split;[|split;[intro;exact Full|]].
   { eapply Permissions.run_weaken_permissions;[| |exact Full];intros x X;apply Bool.orb_true_iff;now left. }
   exists edge,(EligibleLanes.masks (EligibleLanes.Trace r' stop));split;[exact End|].
   apply WindowRun.rejected_outputs;[|exact Result].
   intros j J _ Sig;apply (proj2(EligibleLanes.live_branch _ _ _ _ _ Screen) ltac:(exists j;split;[exact J|apply HashLayout.candidate_of with (pol:=pol);apply Optimized.accepted_eligible,Sig])),Zero.
 - destruct (@ReadyCore.window_done iteration pol bias pc text e adm live scalar d (EligibleLanes.Trace r' stop) next
     Shape Code Scorer N aligned Digits Entry Handoff (conj Post Screen) Frame Active Reached) as (m & u & Rest & End).
   exists ((n+6)+m)%nat,u;split;[|split;[intros False;contradiction|exact End]].
   eapply Permissions.run_append.
   + eapply Permissions.run_weaken_permissions;[| |exact ToBranch];intros x X;
       apply Bool.orb_true_iff;left;apply Bool.orb_true_iff;now left.
   + eapply Permissions.run_weaken_permissions;[| |exact Rest];intros x X;apply Bool.orb_true_iff;now right.
Qed.
End Pair.
