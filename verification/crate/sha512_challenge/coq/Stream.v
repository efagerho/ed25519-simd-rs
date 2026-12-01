(* The loop invariant refers to the original message in each physical lane.
   The chaining words after block b are its reference SHA-512 prefix state. *)
From Coq Require Import List ZArith NArith Bool Strings.Byte Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk.
From Machine Require sym.cursors.StateView.
From SHA512 Require Spec LengthTrailer.
From Ed25519Simd.Sha512Challenge Require Image Frame Output CallFrame CoreSetup CoreInitial
 Loader Lanes Block Rounds Padding BlockInput FirstBlock CompressBlock CompressionEntry CoreFeed CoreRounds.
Local Open Scope Z_scope.

Definition hash entry b j:=Lanes.prefix_state (CompressBlock.messages entry j) b.
Definition ready entry b s:=CallFrame.context entry s /\ reg s RSI=Z.of_nat b /\ reg s R8=Z.of_nat(128*b+64) /\
 CompressBlock.chain (hash entry b) s /\ BlockInput.marked_words (CompressBlock.messages entry) b s.
Definition mask_at entry block s:=forall j,
 kbit s 4 j=(j<?8)%nat && (block=?Loader.last_block (CompressBlock.messages entry j))%nat /\
 kbit s 5 j=(j<?8)%nat && (block<?Loader.last_block (CompressBlock.messages entry j))%nat.
Definition hashed entry b t:=CallFrame.context entry t /\ reg t RSI=Z.of_nat b /\ reg t R8=Z.of_nat(128*b+64) /\
 CompressBlock.chain (hash entry (S b)) t /\ mask_at entry b t.

Lemma begin_stream entry u : FirstBlock.prepared entry u -> ready entry 0 u.
Proof.
 intros [Frame [Count Off] Chain Bytes];split;[exact Frame|split;[exact Count|split;[exact Off|split]]].
 - intros j r J R;apply (Chain r j R J).
 - intros w j b W J B;apply (Bytes w j b W J B).
Qed.

Lemma metadata entry t a code ro : CallFrame.placement entry a code ro -> CallFrame.context entry t ->
 BlockInput.metadata (CompressBlock.messages entry) t.
Proof.
 intros Layout Fr j J;destruct (CallFrame.stack_frame _ _ Fr) as [SP _].
 pose proof (CoreSetup.trailer _ _ (CallFrame.lengths _ _ Fr)
   (fun k K=>proj1 (Frame.slices_fit _ _ _ _ Layout k K)) j J) as [Last Trailer].
 unfold CoreSetup.saved_word in Last,Trailer;unfold Padding.field,Padding.slot,vload;rewrite SP.
 replace (CoreSetup.stack entry+640) with (CoreSetup.stack entry+512+64*Z.of_nat 2) by ring.
 replace (CoreSetup.stack entry+576) with (CoreSetup.stack entry+512+64*Z.of_nat 1) by ring.
 replace (CoreSetup.stack entry+512+64*Z.of_nat 0) with (CoreSetup.stack entry+512) in Trailer by ring.
 split;[exact Last|].
 rewrite LengthTrailer.trailer_correct;exact Trailer.
Qed.
Lemma spill_view s j r : (r<8)%nat ->
 nth r (Block.spill (Rounds.view 80 (CoreRounds.input s j))) 0%N=CoreRounds.input s j (16+r)%nat.
Proof. do 8 (destruct r;[reflexivity|]);lia. Qed.

Definition advances pc code ro rom:=forall slide entry s b,let a:=slide+pc in let table:=slide+ro in
 CallFrame.placement entry a code table -> loaded entry a code -> loaded entry table rom ->
 CallFrame.sources entry s -> ready entry b s -> rip s=w64(a+732) ->
 exists n t,CoreRounds.G.run (CallFrame.permissions entry code a table) (CallFrame.policy entry) n s=Some t /\ rip t=w64(a+Z.of_nat(CoreFeed.offset+length CoreFeed.bytes)) /\ hashed entry b t /\
 (forall x,x<reg s RSP \/ reg s RSP+512<=x -> byte t x=byte s x).
Theorem advance pc code ro rom : length rom=832%nat -> Permissions.encoded_at code 732 Image.padding_ops ->
 CompressionEntry.linked pc code ro -> CoreFeed.native pc code ro rom -> advances pc code ro rom.
Proof.
 intros Size Pad Save Feed slide entry s b a table Layout Text ROM Source [Fr [Count [Off [Chain Words]]]] IP.
 pose proof (proj1 (CallFrame.stack_frame _ _ Fr)) as SP.
 destruct (CompressBlock.compress pc code ro rom slide entry s (hash entry b) b Size Pad Save Feed
   Layout Text ROM Source SP Count Chain (metadata _ _ _ _ _ Layout Fr) Words IP)
   as (n & t & Run & End & Regs & Mem & Mask & Math).
 exists n,t;split.
 { eapply (Permissions.run_weaken_reads _ (CompressBlock.reads (reg s RSP) table));[|exact Run].
   intros x X;apply Bool.orb_true_iff in X as [Area|Area].
   - rewrite SP in Area;eapply CallFrame.stack_read;[| |exact Area];pose proof(CallFrame.stack_below entry);unfold CoreSetup.bp in *;lia.
   - eapply CallFrame.table_read;[| |exact Area];lia. }
 split;[exact End|split;[split|exact Mem]].
 - eapply CallFrame.transfer;[exact Fr| |].
   + intros g G;apply Regs;unfold CallFrame.live,CallFrame.kept_registers in G;cbn in G;intuition congruence.
   + intros x Slot;apply Mem;rewrite SP;pose proof (CallFrame.stack_below entry);unfold CallFrame.saved_slot in Slot;lia.
 - split;[rewrite Regs by discriminate;exact Count|split;[rewrite Regs by discriminate;exact Off|split;[|exact Mask]]].
   intros j r J R;unfold hash;rewrite Lanes.prefix_succ;fold (hash entry b j);rewrite <-(Math j J),spill_view by exact R.
   unfold CoreRounds.input;rewrite Z2N.id by apply w64_range;reflexivity.
Qed.

Definition first pc code ro rom:=forall slide s,let a:=slide+pc in let table:=slide+ro in
 CallFrame.placement s a code table -> loaded s a code -> loaded s table rom -> rip s=w64 a ->
 exists n t,CoreRounds.G.run (CallFrame.permissions s code a table) (CallFrame.policy s) n s=Some t /\ rip t=w64(a+Z.of_nat(CoreFeed.offset+length CoreFeed.bytes)) /\ hashed s 0 t.
Theorem first_compression pc code ro rom : FirstBlock.native pc code ro rom -> advances pc code ro rom -> first pc code ro rom.
Proof.
 intros Init Next slide entry a table Layout Text ROM IP.
 destruct (Init slide entry Layout Text ROM IP) as (n & s & Run & At & Block).
 destruct (Next slide entry s 0%nat Layout Text ROM (CallFrame.after _ _ _ Run) (begin_stream _ _ Block) At)
   as (m & t & Steps & End & Digest & Kept).
 exists (n+m)%nat,t;split;[eapply Permissions.run_append;eassumption|auto].
Qed.
