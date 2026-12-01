(* The final release branch proves every requested digest from the bytes
   actually present at RET, including digests published on earlier blocks. *)
From Coq Require Import List ZArith NArith Bool Strings.Byte Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions BlockWalk.
From Machine.core.theory Require Policy BitWords.
From Ed25519Simd.Sha512Challenge Require FrameReturn.
From Machine Require sym.cursors.StateView.
From SHA512 Require Spec Facts.
From Ed25519Simd.Sha512Challenge Require Frame CoreSetup CoreTail Output Lanes Loader CallFrame Stream Published LoopControl CompressBlock.
Import ListNotations. Local Open Scope Z_scope.
Definition saved:= [RBX;RBP;R12;R13;R14;R15].
Record result (entry t:state):Prop:=Result {
 return_address:rip t=load 8 entry (reg entry RSP);
 return_stack:reg t RSP=reg entry RSP+8;
 callee_saved:forall g,In g saved -> reg t g=reg entry g;
 digests:Output.challenge_digests (StateView.cpu entry) (byte t)
}.
Lemma all_written entry b s : (forall j,(j<8)%nat -> (Loader.last_block (CompressBlock.messages entry j)<b)%nat) ->
 Published.written entry b s -> Output.challenge_digests (StateView.cpu entry) (byte s).
Proof.
 intros All W j J;unfold Output.challenge_digests;cbv zeta;apply nth_ext with (d:=0) (d':=0).
 - rewrite !map_length,seq_length,Facts.sha512_length;reflexivity.
 - intros i I;rewrite map_length,seq_length in I;rewrite Lanes.nth_seq_map by exact I.
   rewrite (map_nth (fun b=>Z.of_N(Byte.to_N b)) _ x00 i).
   assert (R:(i/8<8)%nat) by (apply Nat.div_lt_upper_bound;lia).
   assert (B:(i mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
   pose proof (W j (i/8)%nat (i mod 8)%nat J R B (All j J)) as Cell.
   rewrite <-(Nat.div_mod i 8 ltac:(lia)) in Cell;exact Cell.
Qed.
Lemma pending_bound entry b s : Stream.mask_at entry b s -> LoopControl.pending s<>0 ->
 (b<Lanes.maximum (CompressBlock.messages entry))%nat.
Proof.
 intros Mask More;destruct (Nat.lt_ge_cases b (Lanes.maximum (CompressBlock.messages entry)));[assumption|].
 exfalso;apply More,BitWords.bits_value_zero;intros j J;rewrite (proj2(Mask j)).
 destruct (Nat.ltb_spec j 8) as [J8|Large];[rewrite (proj2 (Nat.ltb_ge b (Loader.last_block (CompressBlock.messages entry j))) ltac:(pose proof (Lanes.maximum_bound (CompressBlock.messages entry) j J8);lia))|];reflexivity.
Qed.
Local Opaque Bits.bits_value.
Lemma finish entry s b pc code ro n : LoopControl.completed code ->
 CallFrame.placement entry pc code ro -> loaded entry pc code ->
 CoreTail.Guard.run (CallFrame.permissions entry code pc ro) (CallFrame.policy entry) n entry=Some s ->
 Stream.hashed entry b s -> Published.written entry (S b) s -> rip s=w64(pc+Z.of_nat LoopControl.start) ->
 LoopControl.pending s=0 -> exists t,CoreTail.Guard.run (CallFrame.permissions entry code pc ro) (CallFrame.policy entry) 6 s=Some t /\ result entry t.
Proof.
 intros Finish Layout Code Run [Fr [_ [_ [_ Mask]]]] Done PC None.
 destruct (CallFrame.stack_frame _ _ Fr) as [SP BP];pose proof (Frame.stack_fits _ _ _ _ Layout) as [SL SH].
 change (reg entry RSP+8<2^64) in SH;pose proof (Frame.image_fits _ _ _ _ Layout) as [Text _].
 destruct (proj1 Text) as [Lo Hi].
 assert (Map:loaded s pc code) by (intros i I;rewrite (CallFrame.after _ _ _ Run _ _ Text (pc+Z.of_nat i) ltac:(lia));apply Code,I).
 assert (Bits:forall j,(j<16)%nat -> kbit s 5 j=false) by exact (proj1 (BitWords.bits_value_zero 16 (kbit s 5)) None).
 destruct (Finish pc s Map Lo Hi PC ltac:(rewrite BP;unfold CoreSetup.bp;lia) Bits) as (t & Ret & Back & Top & Saved & Regs & Mem).
 exists t;split.
 { eapply (run_weaken (RowDispatch.permissions code pc (within (reg s RBP) 16)) _ CoreTail.no_stores _);
     [intros x Bad;discriminate Bad|intros x X;exact X| |exact Ret].
   intros x X;rewrite BP in X;eapply CallFrame.stack_read;[| |exact X];
     pose proof(CallFrame.stack_below entry);unfold CoreSetup.bp in *;lia. }
 constructor.
 - rewrite Back,BP;unfold CoreSetup.bp;replace (reg entry RSP-8+8) with (reg entry RSP) by ring.
   exact (CallFrame.return_word _ _ _ _ _ _ Layout Run).
 - rewrite Top,BP;unfold CoreSetup.bp;replace (reg entry RSP-8+16) with (reg entry RSP+8) by ring.
   apply w64_small;pose proof(reg_range entry RSP);lia.
 - intros g [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
   2: { rewrite Saved,BP;apply (CallFrame.saved_frame _ _ Fr). }
   all: rewrite Regs by discriminate;apply (CallFrame.caller_registers _ _ Fr);unfold CallFrame.kept_registers;cbn;tauto.
 - eapply (all_written entry (S b) t).
   + intros j J;specialize (Bits j ltac:(lia));rewrite (proj2(Mask j)),(proj2(Nat.ltb_lt j 8) J) in Bits.
     cbn [andb] in Bits;apply Nat.ltb_ge in Bits;lia.
   + apply (Published.preserved _ _ _ _ Done);intros;apply Mem.
Qed.
