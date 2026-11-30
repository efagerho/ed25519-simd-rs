From Machine.core.theory Require Basics.
From Ed25519Simd.Decode Require PowAddress.
From Coq Require Import ZArith List Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.WordSemantics sym.cursors.StoreInstructions core.theory.WriteTrace sym.regions.ByteMemory sym.regions.FlatMemory.
From Ed25519Simd.Decode Require Object.
From Ed25519Simd.SignatureScalar Require Object.
From Ed25519Simd.KeyTable Require Object.
From Ed25519Simd.PrepareChunk Require Import Caller Staging Dispatch Composition Audit.
Local Open Scope Z_scope.

Local Opaque decoded scalar_run table_view.

Local Lemma byte_one b : Z.b2z b=1 <-> b=true.
Proof. destruct b;intuition discriminate. Qed.

Lemma prepares p prior incoming slide ts :
 layout p -> byte_memory(original p) -> scalar_inputs common_pc p prior slide ->
 (forall t,WordBounds.data_words(ts t)) -> chunk_result p prior incoming slide ts.
Proof.
 intros Layout Bytes Args Scratch;pose proof(scalar_call common_pc p prior incoming slide Args) as Scalar.
 unfold chunk_result;set (out:=scalar_run common_pc p prior incoming slide) in *;set (s:=regs out 0%nat).
 set (cpu:=table_view p ts prior).
 pose proof(initializes_tables p ts Bytes Scratch) as Init.
 pose proof(built_tables p ts prior Layout Bytes Init) as Tables.
 assert (Lanes:forall sig j,(j<8)%nat -> lane_result p sig j) by (intros;apply decode_lane;assumption).
 assert (Flags:forall j,(j<8)%nat -> (final_flag s (decoded p) j=true <-> accepts p j)).
 { intros;apply valid_lane;auto. }
 split.
 - rewrite ready_correct by exact (proj1 Scalar);split;intros [j [J H]];exists j;split;[exact J|apply Flags;assumption|exact J|apply Flags;assumption].
 - intros _;split;[exact Scalar|];split;[exact Init|];split;[exact Tables|];intros j J.
   set (m:=metadata p cpu s).
   split;[intros;apply staged_bytes;assumption|].
   split;[intros;apply Lanes,J|].
   assert (R:m (selected p+72)=Lanes.octet (decoded p) 1).
   { unfold m,metadata;rewrite write_outside by (unfold flags_offset;lia).
     replace (selected p+72) with ((selected p+r_mask_offset)+0) by (unfold r_mask_offset;ring).
     rewrite write_at by lia;reflexivity. }
   split;[now rewrite R|].
   assert (F:m (selected p+64+Z.of_nat j)=Z.b2z(final_flag s (decoded p) j)).
   { unfold m,metadata;unfold flags_offset;rewrite write_at by lia;now rewrite Nat2Z.id. }
   rewrite F;split.
   + rewrite <-(Flags _ J);exact (byte_one _).
   + split;[destruct(final_flag _ _ _);auto|].
     transitivity (read_word (mem cpu) (selected p+8*Z.of_nat j)).
     * apply Basics.read_le_ext;intros k K;unfold m,metadata;rewrite !write_outside by (unfold flags_offset,r_mask_offset;lia);reflexivity.
     * unfold cpu;rewrite pointer_value by assumption;unfold selected_ptr.
       unfold returned_bit,key_mask.
       destruct(bit _ _);[unfold table_offset,table_stride,tables_offset;ring|reflexivity].
Qed.

Lemma scalar_binding : linked_scalar_call common_pc CommonBytes.symbol_bytes.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma checked_scalar_call p prior incoming slide : scalar_inputs common_pc p prior slide ->
 scalar_handoff p prior incoming slide.
Proof.
 intros [Place [W [Literal _]]].
 set (child:=scalar_entry common_pc p prior slide) in *.
 assert (Fit:BitWords.word64 (workspace p-8)) by exact (proj1 W 4%nat).
 pose proof (SignatureScalar.Audit.returns_correct _ _ _ _ SignatureScalar.Object.assembled_signature_scalar_correct
   slide child incoming Place W Literal) as [_ Result].
 pose proof (SignatureScalar.Audit.write_footprint _ _ _ _ SignatureScalar.Object.assembled_signature_scalar_correct
   slide child incoming) as [Bounds Memory].
 unfold scalar_handoff;fold child.
 destruct (SignatureScalar.Program.run _ _ _ _ child incoming) as [ip out] eqn:R.
 cbn [snd] in Memory. destruct Result as [IP [SP _]].
 split;[exact (scalar_dispatched _ _ _ _ (proj2 (proj2 scalar_binding)) Fit)|].
 split;[rewrite IP;apply scalar_return_word|].
 split;[change (regs out 4%nat=workspace p-8+8) in SP;lia|].
 split.
 - intro x;rewrite Memory,WriteTrace.replay_app,<- (scalar_prefix_memory _ _ _ _ Fit);reflexivity.
 - apply Forall_app;split.
   + unfold scalar_prefix,caller_stores;change (regs (before_scalar p prior) 4%nat) with (workspace p).
     rewrite (word_fits _ Fit).
     constructor;[intros x X;left;change (workspace p<=x<workspace p+64) in X;lia|].
     constructor;[intros x X;left;change (workspace p-8<=x<workspace p-8+8) in X;lia|constructor].
   + eapply Forall_impl;[|exact Bounds]. intros w B x X;right;apply B,X.
Qed.

Local Transparent decoded.
Theorem assembled_prepare_chunk_correct : prepare_chunk_contract.
Proof.
 constructor.
 - vm_compute;reflexivity.
 - vm_compute;repeat split;reflexivity.
 - exact Decode.Object.assembled_decode_correct.
 - exact scalar_binding.
 - apply checked_scalar_call.
 - intros p pad Pad.
   assert (Call:Decode.Caller.caller_result (HelperBytes.address-pc DecodePair)
     (PowAddress.address-pc DecodePair) true pad).
   { destruct pad as [|[|[|[|pad]]]];try lia;vm_compute;repeat split;reflexivity. }
   split;[exact Call|].
   unfold decoded;exact (Chunks.returned_by_caller _ _ Decode.Program.code (staged p) (scratch p) true pad Call).
 - intros [];repeat split;reflexivity.
 - vm_compute;repeat split;reflexivity.
 - exact KeyTable.Object.assembled_key_table_correct.
 - intros p prior incoming slide ts [Layout _];apply prepares,Layout.
Qed.
