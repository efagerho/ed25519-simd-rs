From Machine.core.theory Require Basics.
From Coq Require Import List ZArith Lia.
From Machine Require sym.cursors.Composition.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.WordBounds sym.cursors.WordSemantics sym.cursors.ScalarBytes
 sym.cursors.ScalarWords sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Ed25519Simd.VerifyBatch Require Import Policy Image Return BatchScalar LoadedImage.
From Ed25519Simd.VerifyBatch Require BatchWindow ChunkStaging ChunkRows ScalarInputs WrapperInputs ScalarState.
Local Open Scope Z_scope.

Definition execute (pol:policy) bias p masks:=bind (to_scalar bias p) (fun child=>
 option_map (fun q=>(q,outgoing_masks bias (machine child) masks)) (scalar_call bias masks child)).

Local Opaque SignatureScalar.Program.run outgoing_masks SignatureScalar.Audit.digit_writes.
Lemma valid_words pol bias p masks q bank:well_formed(machine p) -> execute pol bias p masks=Some(q,bank) ->
 byte_memory (mem(machine q)) -> well_formed(machine q).
Proof.
 intros W;unfold execute;destruct(to_scalar bias p) as [v|] eqn:Call;[|discriminate];cbn [bind].
 unfold scalar_call;destruct (_=?_);[|discriminate];destruct(list_eq_dec _ _ _);[|discriminate].
 destruct(SignatureScalar.Program.run _ _ _ _ _ _) as [back out] eqn:R;intro Eq;apply (f_equal (option_map fst)) in Eq;cbn [option_map fst] in Eq;injection Eq as <-.
 exact (ScalarState.returned_words _ _ _ _ _ _ _ _ (segment_wf _ _ _ _ _ W Call) R).
Qed.

Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition result pol bias pc e (pair:cursor*(nat->nat->bool)) :=
 BatchScalar.post pol bias (bias+pc) e (fst pair) /\
 (byte_memory (mem(machine (fst pair))) -> well_formed(machine (fst pair))).

Theorem call_sites pol bias pc e p masks:LoadedImage.environment pol bias e ->
 ChunkStaging.entry (bias+pc) (first_symbol pol-pc) e BatchWindow.first (BatchWindow.remaining e) p ->
 (forall x,BatchWindow.earlier e x -> mem(machine p) x=BatchWindow.before x) ->
 exists child result,ip p=bias+PrepareNative.common /\ regs(machine p) 6%nat=Rows.frame e+512 /\
 to_scalar bias p=Some child /\ scalar_site pol bias e child /\
 scalar_call bias masks child=Some result /\ BatchScalar.post pol bias (bias+pc) e result.
Proof.
 intros Site St Earlier;pose proof Site as [P Image];destruct St as [Target Paid W SP Ret Matrix Metadata [SI [CX [DI Id]]] [Scratch Out] Left Next Saved Tables].
 destruct Saved as [RawSlots BP];assert (Saved:BatchWindow.saved_caller e (machine p)) by (split;[apply BatchWindow.attach;assumption|exact BP]).
 assert (View:input_view e p).
 { split;[exact W|split;[|split;[exact Metadata|split;[exact Saved|split;[exact Id|split;[exact Scratch|]]]]]].
   - intros j sig J;apply Basics.read_le_ext;intros k K;destruct sig.
     + exact (Matrix j 1%nat k J ltac:(lia) K).
     + exact (Matrix j 0%nat k J ltac:(lia) K).
   - constructor;[exact Tables|intros kind j J;unfold WrapperInputs.address,WrapperInputs.field,descriptor;apply Basics.read_le_ext;intros k K;destruct kind].
     + replace (Rows.frame e+704) with (DescriptorStores.bank (Rows.frame e) 3) by (unfold DescriptorStores.bank;ring);exact (Matrix j 3%nat k J ltac:(lia) K).
     + replace (Rows.frame e+640) with (DescriptorStores.bank (Rows.frame e) 2) by (unfold DescriptorStores.bank;ring);exact (Matrix j 2%nat k J ltac:(lia) K). }
 assert (Cursor:BatchWindow.next_descriptor e (regs(machine p) 3%nat)).
 { intros More;rewrite (Next More);unfold ChunkRows.base;rewrite Nat2Z.inj_add.
   replace (regs e 7%nat+(40*Z.of_nat BatchWindow.first+320)) with (regs e 7%nat+40*(Z.of_nat BatchWindow.first+Z.of_nat 8)) by ring.
   rewrite <-Nat2Z.inj_add;fold (ChunkRows.base e (BatchWindow.first+8));rewrite <-(Next More).
   symmetry;apply word_fits,(proj1 W). }
 assert (At:ip p=bias+first_symbol pol).
 { rewrite Target;replace (bias+pc+(first_symbol pol-pc)) with (bias+first_symbol pol) by ring.
   apply word_fits;destruct pol;apply (mapped_word _ _ _ Image _ _ (in_common _) ltac:(vm_compute;reflexivity)). }
 rewrite <-(BatchWindow.live_count e (initial_cpu _ P)) in Left.
 destruct pol.
 assert (Args:arguments e p (common_top Zip215 e)).
 { unfold common_top;rewrite Z.sub_0_r;exact (conj SP (conj DI (conj SI (conj CX (conj Out (conj Left View)))))). }
 destruct (@through_scalar iteration Zip215 bias (bias+pc) e p masks Site Paid At Args Ret Cursor)
    as (q & Run & Post & child & Raw & Input).
 rewrite Raw in Run;cbn [bind] in Run.
 exists child,q;exact (conj At (conj SI (conj Raw (conj Input (conj Run Post))))).
Qed.

Theorem checked pol bias pc e p masks:LoadedImage.environment pol bias e ->
 ChunkStaging.entry (bias+pc) (first_symbol pol-pc) e BatchWindow.first (BatchWindow.remaining e) p ->
 (forall x,BatchWindow.earlier e x -> mem(machine p) x=BatchWindow.before x) ->
 Composition.ensures (Composition.output (execute pol bias p masks)) (result pol bias pc e).
Proof.
 intros Site St Earlier.
 destruct (call_sites pol bias pc e p masks Site St Earlier) as (child & q & _ & _ & Raw & Input & Run & Post).
 set (bank:=outgoing_masks bias (machine child) masks).
 assert (Call:execute pol bias p masks=Some(q,bank)).
 { unfold execute;rewrite Raw;cbn [bind];now rewrite Run. }
 apply Composition.option_result;exists (q,bank);split;[exact Call|split;[exact Post|]].
 exact (valid_words _ _ _ _ _ _ (ChunkStaging.valid _ _ _ _ _ _ St) Call).
Qed.
End Iteration.
