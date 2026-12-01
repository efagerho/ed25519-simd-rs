(* Check the scalar call on the live preparation frame. *)
From Coq Require Import List Bool ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.ScalarWords sym.regions.WordBounds
 sym.cursors.WordSemantics sym.regions.MemoryGeometry core.theory.WriteTrace.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions BlockAccess Policy BlockWalk.
From Machine Require Import sym.cursors.Related sym.cursors.FetchSim.
From Ed25519Simd.SignatureScalar Require CoreReturn.
From Ed25519Simd.VerifyBatch Require Import Audit Return BatchScalar.
From Ed25519Simd.VerifyBatch Require ScalarState ChunkScalar ChunkStaging LinkedCore ScalarAccess.
Local Open Scope Z_scope.

Section Window.
Context `{window:BatchWindow.t}.

Theorem through_window pol bias pc e p ks c : LoadedImage.environment pol bias e ->
 (0<BatchWindow.remaining e)%nat -> ScalarInputs.borrowed e ->
 ChunkStaging.entry (bias+pc) (first_symbol pol-pc) e BatchWindow.first (BatchWindow.remaining e) p ->
 (forall x,BatchWindow.earlier e x -> mem(machine p) x=BatchWindow.before x) ->
 related (machine p) (carry p) ks c -> State.rip c=Bits.w64 (ip p) ->
 exists result n t bank,ChunkScalar.execute pol bias p (fun j k=>ks k j)=Some(result,bank) /\
 BatchScalar.post pol bias (bias+pc) e result /\ well_formed(machine result) /\
 Machine.core.Access.run (ScalarAccess.permissions pol bias e) (store_policy e) n c=Some t /\
 related (machine result) (carry result) bank t /\ State.rip t=Bits.w64(ip result) /\ ScalarInputs.recoded e (StateView.cpu t).
Proof.
 intros site Live Borrow St Earlier Rel PC.
 pose proof (ChunkStaging.valid _ _ _ _ _ _ St) as W.
 pose proof (ChunkStaging.paid _ _ _ _ _ _ St) as Start.
 set(incoming:=fun j k=>ks k j).
 destruct (@ChunkScalar.call_sites window pol bias pc e p incoming site St Earlier)
   as (child & result & StartPC & SrcPtr & Call & ChildSite & Scalar & Post).
 pose proof ChildSite as [Dst Src SP Ret Target Paid Ptr].
 set (bank:=outgoing_masks bias (machine child) incoming).
 assert (Observed:ChunkScalar.execute pol bias p incoming=Some(result,bank)).
 { unfold ChunkScalar.execute;rewrite Call;cbn [bind];now rewrite Scalar. }
 assert (Cur:cursor_at e p ks c) by exact (conj PC (conj W (conj Start Rel))).
 destruct (LinkedCore.segment _ _ _ site _ _ _ _ _ _ _ (in_common pol) Cur Paid Call)
   as (v & Raw & IP & ChildWords & _ & V).
 assert (Second:Machine.core.Access.run (ScalarAccess.glue pol bias e) (store_policy e) 17 c=Some v).
 { eapply (LinkedCore.checked_block _ _ _ site _ _ _ 0 _ _ _ _ _ _ (in_common pol));
     [|exact (ScalarAccess.common_reads _ _ _ (LoadedImage.site_placement site))|exact Cur|
      rewrite Z.add_0_r;exact StartPC| |exact Raw].
   - intros j J;eapply BlockAccess.image_member;[destruct pol;cbn [ScalarAccess.wrappers List.In];tauto|lia].
   - destruct Cur as [_ [WM [_ RM]]];change (State.reg c State.RSI=Rows.frame e+512).
     rewrite (rd_reg _ _ _ _ WM RM);exact SrcPtr. }
 set (top:=common_top pol e) in *.
 assert (Limits: sp e-1200<=top<=sp e-1000) by (unfold top,common_top,Rows.frame,sp;destruct pol;lia).
 destruct (@ScalarInputs.call_inputs window pol bias e child top site Paid Limits Dst Src SP
   Borrow Live Ptr) as [Placement [Order Original]].
 destruct (mapped_now _ _ _ (LoadedImage.site_image site) _ _ _ Paid (in_scalar pol)) as [Code _].
 assert (Image:Machine.core.theory.Program.loaded v (bias+PrepareNative.scalar) scalar_code).
 { exact (rd_image ChildWords V Code). }
 pose proof (proj1 (SignatureScalar.Audit.linked_code _ _ _ _ SignatureScalar.Object.assembled_signature_scalar_correct)) as Linked.
 destruct (CoreReturn.linked _ _ _ Linked bias (machine child) v (carry child) ks
   Placement ChildWords V Image ltac:(now rewrite Target in IP)) as [n [t [Body [Back End]]]].
 fold incoming in End,Back. fold scalar_code scalar_size PrepareNative.scalar in End,Back.
 unfold scalar_call in Scalar. rewrite Target,Z.eqb_refl,(MappedFetch.snapshot_mapped _ _ _ Code) in Scalar.
 destruct (list_eq_dec Z.eq_dec scalar_code scalar_code) as [_|False];[|contradiction].
 destruct (SignatureScalar.Program.run PrepareNative.scalar scalar_size SignatureScalar.OrderBytes.address bias
   (machine child) incoming) as [back out] eqn:CallResult.
 injection Scalar as Result;subst result. cbn [fst snd] in End,Back.
 pose proof (SignatureScalar.Audit.returns_correct _ _ _ _ SignatureScalar.Object.assembled_signature_scalar_correct
   bias (machine child) incoming Placement ChildWords Order) as [_ Spec].
 fold scalar_code scalar_size PrepareNative.scalar in Spec;rewrite CallResult in Spec.
 destruct Spec as [Return [Stack [_ [_ [Bytes [Mask Digits]]]]]].
 assert (WF:well_formed out) by (eapply ScalarState.returned_words;[exact ChildWords|exact CallResult|exact Bytes]).
 assert (Allows:Policy.includes (store_policy e) (SignatureScalar.Audit.output_policy (machine child))).
 { intros x Allow;apply store_policy_spec;right;left. apply andb_true_iff in Allow as [L H].
   apply Z.leb_le in L;apply Z.ltb_lt in H;rewrite Dst in L,H;unfold span;lia. }

 eexists;exists (17+n)%nat,t,bank;split;[exact Observed|split;[exact Post|split;[exact WF|split]]].
 - apply Permissions.run_join with (t:=v).
   + exact Second.
   + eapply (Permissions.run_weaken (SignatureScalar.Audit.access (machine child) (bias+PrepareNative.scalar)
       scalar_code (bias+SignatureScalar.OrderBytes.address)));[exact Allows|intros x X;exact X| |exact Body].
     intros x;rewrite (ScalarAccess.callee_reads _ _ _ _ ChildSite Borrow Live);auto.
 - split;[exact End|split;[rewrite Back,Return;apply eq_sym,Basics.w64_small,ByteRanges.read_word_bound,ChildWords|]].
   unfold ScalarInputs.recoded;change (regs (StateView.cpu t) 0%nat) with (State.reg t State.RAX).
   split;[rewrite (rd_reg _ _ _ _ WF End State.RAX);exact Mask|].
   intros j J;specialize (Digits j J);cbv zeta in Digits|-*.
   rewrite (Original j J),Dst in Digits.
   rewrite (rd_reg _ _ _ _ WF End State.RAX).
   replace (SignatureScalar.Audit.digits (StateView.cpu t) (scratch e+512) j)
     with (SignatureScalar.Audit.digits out (scratch e+512) j);[exact Digits|].
   unfold SignatureScalar.Audit.digits;apply map_ext;intro k';cbn [StateView.cpu mem];now rewrite (rd_mem _ _ _ _ WF End).
Qed.
End Window.
