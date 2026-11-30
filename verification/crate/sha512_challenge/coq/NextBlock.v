(* Reload both halves for the next SHA block. All message pointers, lengths
   and bytes are tied to the original entry, even after other digests were
   stored. Both helper calls use the same eight-byte stack slot. *)
From Coq Require Import List ZArith Bool Lia Strings.Byte.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Program BlockWalk.
From Machine.core.theory Require Policy.
From Machine Require sym.cursors.StateView.
From Ed25519Simd.Sha512Challenge Require Frame CoreSetup CoreTranspose FirstBlock RowLoader RowCall
 RowDispatch RowFrame LoopControl CallFrame Stream Published CompressBlock Lanes Loader Rows Output.
Local Open Scope Z_scope.

Definition native pc code ro rom:=forall slide entry s b,let a:=slide+pc in let table:=slide+ro in
 CallFrame.placement entry a code table -> loaded entry a code -> loaded entry table rom -> CallFrame.sources entry s ->
 Stream.hashed entry b s -> Published.written entry (S b) s -> (S b<=Lanes.maximum (CompressBlock.messages entry))%nat ->
 rip s=w64(a+Z.of_nat LoopControl.start) -> LoopControl.pending s<>0 ->
 exists n t,RowDispatch.Guard.run (CallFrame.permissions entry code a table) (CallFrame.policy entry) n s=Some t /\ rip t=w64(a+732) /\
 Stream.ready entry (S b) t /\ Published.written entry (S b) t.

Theorem reload pc code ro rom : length rom=832%nat -> FirstBlock.link pc code ro ->
 CoreTranspose.native pc code ro rom -> RowLoader.native code -> LoopControl.continuing code -> native pc code ro rom.
Proof.
 intros Size Sites Trans Loader Next slide entry s b a table Layout Text ROM Source
   [Fr [Block [Offset [Chain Mask]]]] Done Bound PC More.
 destruct (CallFrame.stack_frame _ _ Fr) as [SP BP];destruct (CallFrame.array_registers _ _ Fr) as [Ptrs Lengths].
 destruct (CallFrame.images _ _ _ _ Layout _ _ Size Text ROM Source) as [Code _].
 pose proof (CallFrame.push_policy _ _ _ _ _ Layout SP) as Sub.
 pose proof (CallFrame.pushed _ _ _ _ Layout s (a+Z.of_nat LoopControl.resume) Source SP) as Borrowed.
 destruct (Frame.image_fits _ _ _ _ Layout) as [Image _];destruct (proj1 Image) as [Lo Hi].
 destruct (Frame.tables_fit _ _ _ _ Layout) as [_ [_ [_ L]]];pose proof (proj2(proj1 L)) as LE;change (reg entry R8+64<=2^64) in LE.
 pose proof (Frame.stack_fits _ _ _ _ Layout) as [SL SH];change (0<=CoreSetup.stack entry-8) in SL.
 pose proof (Frame.cursor_fits _ _ (fun k K=>proj1(Frame.slices_fit _ _ _ _ Layout k K)) Bound) as Limit.
 change (0<=128*Z.of_nat(S b)+128<2^64) in Limit.
 destruct (Next a s Code Lo Hi PC More ltac:(lia) ltac:(intros i I;apply Bool.not_true_is_false;intro Y;
   pose proof (Sub _ Y);pose proof (CallFrame.immutable _ _ _ Image (a+Z.of_nat i) ltac:(lia));congruence)
   ltac:(now rewrite Lengths) ltac:(rewrite Offset;lia) ltac:(intros j J;
     exact (CallFrame.fits _ _ _ _ Layout _ Borrowed j J Lengths Ptrs)))
   as (n & u & Run & At & Count & Top & Off & Mem & Upper & Vec & Regs).
 assert (SourcesU:CallFrame.sources entry u) by
   (intros addr size A x X;unfold byte;rewrite Mem;apply (Borrowed addr size A x X)).
 assert (SPu:reg u RSP=CoreSetup.stack entry) by congruence.
 assert (Ou:reg u R8=Z.of_nat(128*S b)) by (rewrite Off,Offset,w64_small;lia).
 assert (Cnt:reg u RSI=Z.of_nat(S b)) by (rewrite Count,Block,w64_small;lia).
 destruct (FirstBlock.both_halves pc ro slide code rom entry Layout Size Text ROM Sites Trans Loader (128*S b)%nat u SourcesU SPu
   ltac:(rewrite Regs;unfold RowFrame.saved;intuition discriminate)
   ltac:(rewrite Regs;unfold RowFrame.saved;intuition discriminate) Ou ltac:(lia) At)
   as (m & t & Body & End & Advance & G & M & H & Words).
 assert (Across:forall x,(x<CoreSetup.stack entry-8 \/ CoreSetup.stack entry<=x) -> byte t x=byte s x).
 { intros x X;unfold byte;rewrite M;change (byte (RowCall.pushed u (a+514)) x=byte s x).
   rewrite CallFrame.pushed_byte by (rewrite SPu;lia). unfold byte;rewrite Mem;apply CallFrame.pushed_byte;rewrite SP;lia. }
 exists (n+m)%nat,t;split.
 { eapply Access.run_append;[|exact Body].
   eapply (Access.run_weaken (RowDispatch.permissions code a (RowCall.reads s (a+Z.of_nat LoopControl.resume))) _ _ _ _ Sub);
    [intros x X;exact X| |exact Run].
   exact (CallFrame.call_reads _ _ _ _ _ _ Layout Borrowed SP Lengths Ptrs). }
 split;[exact End|split].
 - split.
   + eapply CallFrame.transfer;[exact Fr| |].
     * intros g Live;unfold CallFrame.live,CallFrame.kept_registers in Live;cbn in Live.
       destruct Live as [<-|Live];[rewrite G,Top;unfold RowFrame.saved;intuition discriminate|].
       rewrite G,Regs;unfold RowFrame.saved;intuition congruence.
     * intros x X;apply Across;right;unfold CallFrame.saved_slot in X;pose proof(CallFrame.stack_below entry);lia.
   + split;[rewrite G;unfold RowFrame.saved;intuition discriminate|split;[rewrite Advance,Ou,w64_small;lia|split]].
     * intros j r J R;rewrite H,Vec by lia;apply Chain;assumption.
     * intros w j k W J K;set (msg:=CompressBlock.messages entry j).
       destruct (Nat.lt_ge_cases w 8) as [High|Low].
       -- rewrite (proj1(Words w j k High J K)),Upper by lia.
          unfold LoopControl.pushed;rewrite (CallFrame.message_byte _ _ _ _ Layout _ Borrowed j (128*b+64)%nat (8*w+7-k)%nat J ltac:(lia) Lengths Ptrs Offset).
          replace (128*S b+8*w+7-k)%nat with (128*S b+(8*w+7-k))%nat by lia.
          unfold msg,CompressBlock.messages;rewrite Rows.message_at by lia;f_equal;lia.
       -- set (r:=(w-8)%nat);assert (R:(r<8)%nat) by (unfold r;lia);assert (I:w=(8+r)%nat) by (unfold r;lia).
          rewrite I,(proj2(Words r j k R J K)).
          replace (128*S b+8*(8+r)+7-k)%nat with (128*S b+64+(8*r+7-k))%nat by lia.
          unfold msg,CompressBlock.messages;rewrite Rows.message_at by lia;f_equal;lia.
 - apply (Published.preserved _ _ _ _ Done);intros x X;apply Across.
   pose proof (Published.disjoint _ _ _ _ _ Layout X);pose proof (CallFrame.stack_below entry);unfold CoreSetup.bp in *;lia.
Qed.
