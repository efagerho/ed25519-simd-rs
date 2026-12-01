(* Interpret the SHA entry registers and live memory directly as the original
   descriptor's R, public key and message, with the policy's lane selection. *)
From Coq Require Import List ZArith Lia.
From Ed25519 Require Import Signature.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory.
From Machine.core Require State Bits Step.
From Machine.core.theory Require Basics Program Permissions Images.
From Ed25519Simd.Sha512Challenge Require FrameEnter.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related.
From Machine Require sym.cursors.CursorProgram sym.cursors.CursorPath sym.cursors.StateView sym.cursors.CoreWrites.
From Ed25519Simd.Sha512Challenge Require Output Audit Object.
From Ed25519Simd.VerifyBatch Require Import Audit.
From Ed25519Simd.VerifyBatch Require LinkedCore ScoreBodyCore ScorePublishCore HashAccess ExitAccess DispatchAccess.

Local Open Scope Z_scope.
Module C:=CursorProgram.

Lemma send_count pol bias pc text e : admissible pol bias pc text e -> (0<Scatter.count e)%nat ->
 C.counted_masks e (Return.writable e) (Return.store_policy e) ((2+3)+7) (HashEntry.execute bias pc text).
Proof.
 intros Adm Live;pose (allow:=fun x=>proj2(Return.store_policy_spec e x)).
 pose (placed:=LinkedCore.placed _ _ _ _ _ Adm Live).
 unfold HashEntry.execute,HashLengths.execute;apply C.masks_then;[apply C.scalar_then|apply C.counted_keep].
 - apply (C.segment_procedure _ _ _ _ allow placed);left;auto.
 - intros p ks q out Run;exact (C.masked_count _ _ _ _ _ _ _ _ _ Run).
 - apply (C.segment_procedure _ _ _ _ allow placed);left;auto.
Qed.

Lemma sent pol bias pc text e p ks q bank s : admissible pol bias pc text e -> (0<Scatter.count e)%nat ->
 Image.matches pc (destination pol) text -> HashEntry.bound pc text -> ip p=Bits.w64(bias+pc+385) ->
 regs(machine p) 0%nat=1 -> regs(machine p) 4%nat=Rows.frame e -> HashEntry.execute bias pc text p ks=Some(q,bank) ->
 accounted e (Return.writable e) q -> cursor_at e p ks s -> exists t,
 Machine.core.Access.run (DispatchAccess.hash_permissions (bias+pc) text (Rows.frame e)) (Return.store_policy e) 12 s=Some t /\
 cursor_at e q bank t.
Proof.
 intros Adm Live Shape Bound PC AX SP Go Paid At.
 destruct (C.fixed_native _ _ _ _ _ _ _ _ (send_count _ _ _ _ _ Adm Live _ _ _ _ Go) s At (proj1 Paid)) as (t & Raw & End).
 pose proof At as [IP [W [Account Rel]]].
 destruct (batch_inputs _ _ _ _ _ Adm Live) as [Place [_ [[Fit Away] _]]].
 assert (Map:Images.images_ok bias ((pc,text)::nil) s).
 { intros a bs [Eq|[]];injection Eq as <- <-;split;[|exact Fit].
   exact (rd_image W Rel (image_after _ _ _ _ _ Account (entry_text _ _ _ _ _ Adm) Away)). }
 assert (RO:Images.readonly bias ((pc,text)::nil) (Return.store_policy e)).
 { intros a bs [Eq|[]] j J;injection Eq as <- <-;apply Bool.not_true_is_false;intro Hit.
   apply (Away (bias+pc+Z.of_nat j) ltac:(lia));now apply Return.store_policy_spec. }
 destruct (Return.stack_ok _ (Return.caller_buffers _ Place)) as [[L H] _].
 assert (Args:State.rip s=Bits.w64(bias+pc+385) /\ State.reg s State.RAX=1 /\ State.reg s State.RSP=Rows.frame e).
 { split;[now rewrite IP,PC,Basics.w64_idem|split;rewrite (rd_reg _ _ _ _ W Rel);assumption]. }
 exists t;split;[|exact End];exact (proj1 (DispatchAccess.hash (Return.store_policy e) bias pc _ text (Rows.frame e) Shape Bound
   ltac:(unfold Rows.frame,Return.sp in *;lia) ltac:(unfold Rows.frame,Return.sp in *;lia) RO s t Map Args Raw)).
Qed.

Lemma input_view e q bank s : cursor_at e q bank s -> forall j,
 Output.challenge_input (StateView.cpu s) j=Output.challenge_input (machine q) j.
Proof.
 intros [_ [WF [_ R]]] j.
 assert (Word:forall a,read_word (State.byte s) a=read_word (mem(machine q)) a).
 { intro a;apply (preserved_read 8 (fun _=>True));[intros x _;apply (rd_mem _ _ _ _ WF R)|auto]. }
 assert (Bytes:forall a n,Output.input_bytes (State.byte s) a n=Output.input_bytes (mem(machine q)) a n).
 { intros a n;unfold Output.input_bytes;apply map_ext;intro i;now rewrite (rd_mem _ _ _ _ WF R). }
 unfold Output.challenge_input,Output.message_length;change (mem(StateView.cpu s)) with (State.byte s).
 change (regs(StateView.cpu s) 1%nat) with (State.reg s State.RCX).
 change (regs(StateView.cpu s) 2%nat) with (State.reg s State.RDX).
 change (regs(StateView.cpu s) 6%nat) with (State.reg s State.RSI).
 change (regs(StateView.cpu s) 8%nat) with (State.reg s State.R8).
 rewrite !(rd_reg _ _ _ _ WF R),!Word,!Bytes;reflexivity.
Qed.

Section Call.
Context {window:BatchWindow.t}.
Variables (pol:Ed25519.Equations.policy) (bias pc:Z) (text:list Z) (e:cpu).
Hypotheses (adm:admissible pol bias pc text e) (remaining:(0<BatchWindow.remaining e)%nat).
Lemma borrowed : NativeHash.messages_immutable e.
Proof.
 pose proof (BatchWindow.total e remaining) as Total;assert (Live:(0<Scatter.count e)%nat) by lia.
 destruct(batch_inputs _ _ _ _ _ adm Live) as [_ [[_ Slices] _]].
 intros j k J K;destruct (Slices _ (BatchWindow.live_row e j remaining)) as [_ [_ [_ B]]].
 apply B;unfold NativeHash.field in K|-*;lia.
Qed.

Lemma setup p q bank s :
 HashLayout.flags pol e (machine p) ->
 HashLayout.active pol e -> ScoreSetup.bound pol pc text -> ScoreInputs.inputs pol e (machine p) ->
 (forall j,(j<8)%nat -> HashLayout.eligible pol e j ->
   Output.challenge_input (StateView.cpu s) j=(r_bytes(HashLayout.row e j)++key_bytes(HashLayout.row e j)++message(HashLayout.row e j))%list) ->
 HashEntry.entry bias pc e p q -> cursor_at e q bank s ->
 Sha512Challenge.Frame.placement (machine q) (bias+HashEntry.callee)
   (Z.of_nat(length Sha512Challenge.ObjectBytes.symbol_bytes)) (bias+NativeHash.literal) ->
 exists n t,(forall on,HashLayout.selection pol e on ->
   Machine.core.Access.run (HashAccess.permissions bias e on) (Return.store_policy e) n s=Some t) /\
 State.rip t=bias+pc+458 /\ Sha512Challenge.Returned.result s t /\
 ScoreBodyCore.handoff pol bias pc text e t.
Proof.
 intros Flags Active Scorer Inputs Original E Cur Layout;pose proof Cur as [IP [WF [Paid R]]];pose proof (BatchWindow.total e remaining) as Total.
 assert (Live:(0<Scatter.count e)%nat) by lia.
 destruct (batch_inputs _ _ _ _ _ adm Live) as [P _].
 pose proof (callee_image _ _ _ _ _ adm Live) as I;pose (site:=LoadedImage.Environment P I).
 pose proof (LinkedCore.loaded _ _ _ site _ _ _ _ _ Cur (HashEntry.in_image pol)) as Text.
 pose proof (LinkedCore.loaded _ _ _ site _ _ _ _ _ Cur (NativeHash.literal_image pol)) as ROM.
 pose proof (Sha512Challenge.CallFrame.placement_view _ _ _ _ _ _ _ WF R Layout) as Frame.
 rewrite (HashEntry.target _ _ _ _ _ E) in IP.
 destruct (Sha512Challenge.Audit.core_return _ _ _ _ Sha512Challenge.Object.assembled_sha512_challenge_correct
   bias s Frame Text ROM IP) as (n & t & Checked & Digest).
 pose proof (Permissions.run_erases _ _ _ _ _ Checked) as Run.
 destruct (HashEntry.args _ _ _ _ _ E) as [SP [DI _]].
 assert (Top:State.reg s State.RSP=Rows.frame e-8) by (rewrite (rd_reg _ _ _ _ WF R);exact SP).
 assert (Dst:State.reg s State.RDI=Rows.frame e) by (rewrite (rd_reg _ _ _ _ WF R);exact DI).
 assert (Sub:forall x,State.writable (Sha512Challenge.CallFrame.policy s) x=true -> Return.writable e x).
 { intros x X;apply Sha512Challenge.CallFrame.writable_at in X;left.
   change (Sha512Challenge.CoreSetup.stack s-8<=x<State.reg s State.RSP \/ State.reg s State.RDI<=x<State.reg s State.RDI+512) in X.
   pose proof (Z.mod_pos_bound (Sha512Challenge.CoreSetup.bp s) 64 ltac:(lia)) as Mod;unfold Sha512Challenge.CoreSetup.stack,Sha512Challenge.CoreSetup.bp in *.
   rewrite Top in Mod;rewrite Top,Dst in X;unfold Return.span,Return.sp,Rows.frame in *;lia. }
 assert (Steps:forall on,HashLayout.selection pol e on ->
   Machine.core.Access.run (HashAccess.permissions bias e on) (Return.store_policy e) n s=Some t).
 { intros on Select. eapply Permissions.run_weaken;[| | |exact Checked].
   - intros x X;apply Return.store_policy_spec,Sub,X.
   - intros x X;exact X.
   - intros x;rewrite <-(HashAccess.reads _ _ _ _ _ _ _ _ E Cur);[auto|].
     intros j J;apply Bool.eq_true_iff_eq;rewrite (Flags j J);symmetry;apply Select,J. }
 assert (PC:State.rip t=bias+pc+458) by (rewrite (Sha512Challenge.Returned.return_address _ _ Digest),Top,(rd_word _ _ _ _ WF R);
   exact (HashEntry.back _ _ _ _ _ E)).
 pose proof (ScoreInputs.at_hash _ _ _ _ _ _ P Inputs E) as Prepared.
 assert (Outside:forall x,x<Return.sp e-16384 \/ Rows.frame e+512<=x -> State.byte t x=mem(machine q) x).
 { intros x X;rewrite <-(rd_mem _ _ _ _ WF R).
   rewrite (Machine.core.theory.Policy.run_confined _ _ _ _ Run);[reflexivity|].
   apply Bool.not_true_is_false;intro Bad;apply Sha512Challenge.CallFrame.writable_at in Bad.
   change (Sha512Challenge.CoreSetup.stack s-8<=x<State.reg s State.RSP \/ State.reg s State.RDI<=x<State.reg s State.RDI+512) in Bad.
   pose proof (Z.mod_pos_bound (Sha512Challenge.CoreSetup.bp s) 64 ltac:(lia)) as Mod.
   unfold Sha512Challenge.CoreSetup.stack,Sha512Challenge.CoreSetup.bp in *;rewrite Top in Mod;rewrite Top,Dst in Bad.
   unfold Rows.frame,Return.sp in *;lia. }
 assert (InputsAt:ScoreInputs.inputs pol e (StateView.cpu t)).
 { apply (ScoreInputs.preserve _ _ _ _ Prepared).
   - intros r [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
     all: match goal with |- regs (StateView.cpu ?ended) ?i = ?rhs =>
       change (State.reg ended (ProgramLayout.gpr_nat i)=rhs);
       rewrite (Sha512Challenge.Returned.callee_saved _ _ Digest) by (simpl;tauto);
       exact (rd_reg _ _ _ _ WF R (ProgramLayout.gpr_nat i)) end.
   - intros x X;apply Outside;unfold BatchWindow.external_byte,Rows.frame,Return.sp in *;lia.
   - intros x X;apply Outside;destruct(Return.scratch_stack _ (Return.caller_buffers _ P));
       unfold ScoreBuffers.region,ByteRanges.disjoint,Return.span,Rows.frame,Return.sp in *;lia. }
 assert (SPt:State.reg t State.RSP=Rows.frame e) by (rewrite (Sha512Challenge.Returned.return_stack _ _ Digest),Top;lia).
 exists n,t;split;[exact Steps|split;[exact PC|split;[exact Digest|]]].
 destruct (CoreWrites.handoff _ _ _ _ _ _ _ _ Sub Cur Run) as (ws & _ & Returned).
 set (prior:=CoreWrites.resume q t ws) in *.
 apply (ScoreBodyCore.launch _ _ _ _ _ adm Live prior (State.kmasks t) t remaining Active Scorer InputsAt PC SPt Returned).
 intros j J On;pose proof (VerifyBatch.Digest.sha_to_scalar (StateView.cpu s) (State.byte t) j J
   (Sha512Challenge.Returned.digests _ _ Digest)) as Scalar.
 change (regs(StateView.cpu s) 7%nat) with (State.reg s State.RDI) in Scalar.
 rewrite Dst,(Original j J On) in Scalar;exact Scalar.
Qed.

Lemma hashes p q bank s : ScoreSetup.bound pol pc text -> ScoreInputs.inputs pol e (machine p) ->
 HashLayout.active pol e -> PreparedInputs.encodings e (machine p) -> HashLayout.flags pol e (machine p) ->
 HashEntry.entry bias pc e p q -> cursor_at e q bank s ->
 (forall j,(j<8)%nat -> let row:=HashLayout.row e j in
 let input:=Output.challenge_input (StateView.cpu s) j in
 (HashLayout.eligible pol e j -> input=(r_bytes row++key_bytes row++message row)%list) /\
 (~HashLayout.eligible pol e j -> input=(r_bytes row++key_bytes row)%list)) /\
 exists n t,(forall on,HashLayout.selection pol e on ->
   Machine.core.Access.run (HashAccess.permissions bias e on) (Return.store_policy e) n s=Some t) /\
 State.rip t=bias+pc+458 /\ Sha512Challenge.Returned.result s t /\
 ScoreBodyCore.handoff pol bias pc text e t.
Proof.
 intros Scorer Inputs Active Enc Flags Entry Cur;pose proof Cur as [PC [W [_ Track]]].
 pose proof (BatchWindow.total e remaining) as Total;assert (Live:(0<Scatter.count e)%nat) by lia.
 pose proof (NativeHash.challenge_bytes bias pc e p q (proj1(batch_inputs _ _ _ _ _ adm Live))
   borrowed Enc Entry) as Input.
 pose proof (HashLayout.placement pol bias pc text e p q adm remaining Flags Entry) as Layout.
 assert (Original:forall j,(j<8)%nat -> HashLayout.eligible pol e j ->
    Output.challenge_input (StateView.cpu s) j=(r_bytes(HashLayout.row e j)++key_bytes(HashLayout.row e j)++message(HashLayout.row e j))%list).
 { intros j J On;rewrite (input_view _ _ _ _ Cur),Input by exact J;now rewrite (proj2(Flags j J) On). }
 split;[|exact (setup _ _ _ _ Flags Active Scorer Inputs Original Entry Cur Layout)].
 intros j J;cbv zeta;rewrite (input_view _ _ _ _ Cur),Input by exact J.
 specialize (Flags j J);destruct (HashLengths.enabled _ _ _) eqn:On.
 - split;[reflexivity|intros Off;exfalso;apply Off,Flags;reflexivity].
 - rewrite app_nil_r;split;[intros Yes;apply Flags in Yes;discriminate|reflexivity].
Qed.

(* The ZIP-215 entry follows one checked run from SHA through scatter and the
   window decision. Only the scorer's code and operand regions differ. *)
Definition publication_permissions on:=Permissions.join (HashAccess.permissions bias e on)
 (Permissions.join (ScoreArgumentAccess.permissions (bias+pc) text (Rows.frame e))
    (ScorePublishCore.permissions (ScoreBodyCore.permissions pol bias e) bias pc text e)).

Theorem published p q bank s : Image.matches pc (destination pol) text -> DispatchBounds.bound pc text ->
 ScoreSetup.bound pol pc text -> ScoreInputs.inputs pol e (machine p) -> HashLayout.active pol e ->
 PreparedInputs.encodings e (machine p) -> HashLayout.flags pol e (machine p) ->
 HashEntry.entry bias pc e p q -> cursor_at e q bank s ->
 exists n t,(forall on,HashLayout.selection pol e on ->
    Machine.core.Access.run (publication_permissions on) (Return.store_policy e) n s=Some t) /\
 WindowRun.finished pol bias pc e t.
Proof.
 intros Shape Bound Scorer Input Active Enc Flags Entry Cur.
 destruct (hashes _ _ _ _ Scorer Input Active Enc Flags Entry Cur)
   as [_ (a & t & SHA & _ & _ & child & Args & Scored)].
 destruct (ScorePublishCore.guarded_window _ _ _ _ _ _ _ adm Shape Bound remaining Scored) as (b & final & Tail & End).
 exists (a+(15+b))%nat,final;split;[|exact End].
 intros on Mask;eapply Permissions.run_join;[exact (SHA on Mask)|eapply Permissions.run_join;eassumption].
Qed.

(* Hash and publish the window on the state returned by preparation. *)
Theorem after_prefix perm n start p q bank s :
 Machine.core.Access.run perm (Return.store_policy e) n start=Some s ->
 Image.matches pc (destination pol) text -> DispatchBounds.bound pc text ->
 ScoreSetup.bound pol pc text -> ScoreInputs.inputs pol e (machine p) -> HashLayout.active pol e ->
 PreparedInputs.encodings e (machine p) -> HashLayout.flags pol e (machine p) ->
 HashEntry.entry bias pc e p q -> cursor_at e q bank s ->
 exists m t,(forall on,HashLayout.selection pol e on ->
 Machine.core.Access.run (Permissions.join perm (publication_permissions on)) (Return.store_policy e) (n+m) start=Some t) /\
 WindowRun.finished pol bias pc e t.
Proof.
 intros Prefix Shape Bound Scorer Input Active Enc Flags Entry Cur.
 destruct (published _ _ _ _ Shape Bound Scorer Input Active Enc Flags Entry Cur) as (m & t & Run & End).
 exists m,t;split;[intros on Mask;eapply Permissions.run_join;[exact Prefix|exact (Run on Mask)]|exact End].
Qed.
End Call.
