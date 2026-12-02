From Machine.core.theory Require Basics.
From Ed25519Simd.Decode Require PowAddress.
From Coq Require Import ZArith List Lia.
From Machine Require Import sym.regions.ByteMemory sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Machine.core Require State.
From Machine.core.theory Require Import BlockWalk.
From Ed25519Simd.Decode Require Object.
From Ed25519Simd.KeyTable Require Object.
From Ed25519Simd.PrepareChunk Require Import Caller Staging Dispatch Composition ScalarEntry Audit.
Import ListNotations. Local Open Scope Z_scope.

Local Opaque decoded table_bytes.

Local Lemma byte_one b : Z.b2z b=1 <-> b=true.
Proof. destruct b;intuition discriminate. Qed.

Lemma prepares p out ts :
 layout p -> byte_memory(original p) -> scalar_result p out ->
 (forall t,WordBounds.data_words(ts t)) -> chunk_result p out ts.
Proof.
 intros Layout Bytes Scalar Scratch.
 unfold chunk_result;set (s:=State.reg out State.RAX);set (tables:=table_bytes p ts).
 pose proof(initializes_tables p ts Bytes Scratch) as Init.
 pose proof(built_tables p ts Layout Bytes Init) as Tables.
 assert (Lanes:forall sig j,(j<8)%nat -> lane_result p sig j) by (intros;apply decode_lane;assumption).
 assert (Flags:forall j,(j<8)%nat -> (final_flag s (decoded p) j=true <-> accepts p j)).
 { intros;apply valid_lane;auto. }
 split.
 - rewrite ready_correct by exact (proj1 Scalar);split;intros [j [J H]];exists j;split;[exact J|apply Flags;assumption|exact J|apply Flags;assumption].
 - intros _;split;[exact Scalar|];split;[exact Init|];split;[exact Tables|];intros j J.
   set (m:=metadata p tables s).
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
     transitivity (read_word tables (selected p+8*Z.of_nat j)).
     * apply Basics.read_le_ext;intros k K;unfold m,metadata;rewrite !write_outside by (unfold flags_offset,r_mask_offset;lia);reflexivity.
     * unfold tables;rewrite pointer_value by assumption;unfold selected_ptr.
       unfold returned_bit,key_mask.
       destruct(bit _ _);[unfold table_offset,table_stride,tables_offset;ring|reflexivity].
Qed.

Lemma scalar_binding : linked_scalar_call common_pc CommonBytes.symbol_bytes.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma glue_at : decode_block 17 [(0,CommonBytes.symbol_bytes)] 0=Some (glue (scalar_rel common_pc)).
Proof. vm_compute;reflexivity. Qed.

Lemma placed_layout p : placement p -> scalar_layout p.
Proof.
 intros (_ & _ & _ & Fits & Stack & _ & Table & TableApart & _ & _ & Lanes).
 pose proof (Fits _ ltac:(left;reflexivity)) as Scratch.
 pose proof (Fits _ ltac:(right;right;left;reflexivity)) as Frame.
 pose proof (TableApart _ ltac:(right;right;left;reflexivity)) as Apart.
 cbn [fst snd] in *;unfold fits64,disjoint in *.
 constructor;unfold fits64,disjoint,digits_offset;try lia.
 intros j J;destruct (Lanes true j J) as [Fit Sep];cbv zeta in Fit,Sep.
 pose proof (Sep _ ltac:(left;reflexivity)) as S1;pose proof (Sep _ ltac:(right;right;left;reflexivity)) as S2.
 unfold s_ptr,scalar_offset,fits64,disjoint in *;cbn [fst snd] in *;lia.
Qed.

Lemma checked_scalar_call slide perm pol p c : placement p ->
 scalar_setup common_pc CommonBytes.symbol_bytes slide perm pol p c ->
 exists k t,Machine.core.Access.run perm pol k c=Some t /\ scalar_handoff slide p t.
Proof. intros P S;exact (called _ _ _ _ _ _ _ glue_at (placed_layout p P) S). Qed.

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
 - intros p out ts [Layout _];apply prepares,Layout.
Qed.
