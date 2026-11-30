(* One actual compression from its 128 marked bytes. The same theorem works
   for the entry block and later iterations with an arbitrary chaining state. *)
From Coq Require Import List ZArith NArith Bool Lia Strings.Byte.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Memory Program Access BlockWalk.
From Machine.core.theory Require Policy.
From Machine Require sym.cursors.StateView.
From SHA512 Require Spec LengthTrailer.
From Ed25519Simd.Sha512Challenge Require Import CoreRounds.
From Ed25519Simd.Sha512Challenge Require Image CoreSetup CoreInitial CallFrame FirstBlock Frame Output
 Loader Block Rounds Padding BlockInput CompressionEntry CoreFeed CoreCompression.
Local Open Scope Z_scope.

Definition chain h s:=forall j r,(j<8)%nat -> (r<8)%nat -> lane s (16+r)%nat j=Z.of_N(nth r (Block.spill (h j)) 0%N).
Lemma agree h s j block : (j<8)%nat -> chain h s ->
 (forall r,(r<16)%nat -> input s j r=nth r (Block.first_words block) 0%N) ->
 CoreCompression.agrees 0 s j (Block.load_regs (h j) block).
Proof.
 intros J Chain Word;assert (All:forall r,(r<24)%nat -> input s j r=Block.load_regs (h j) block r).
 { intros r R;unfold Block.load_regs;destruct (Nat.ltb_spec r 16);[now apply Word|].
   replace r with (16+(r-16))%nat at 1 by lia;unfold input;rewrite Chain,N2Z.id by lia;reflexivity. }
 split;[unfold Rounds.view;f_equal;apply All;apply Nat.ltb_lt;reflexivity|intros;apply All;lia].
Qed.
Definition messages s:=Output.challenge_input (StateView.cpu s).
Definition state_after entry s t h block:=
 (forall g,g<>R10 -> g<>RDX -> reg t g=reg s g) /\
 (forall x,x<reg s RSP \/ reg s RSP+512<=x -> byte t x=byte s x) /\
 (forall j,kbit t 4 j=(j<?8)%nat && (block=?Loader.last_block(messages entry j))%nat /\
           kbit t 5 j=(j<?8)%nat && (block<?Loader.last_block(messages entry j))%nat) /\
 forall j,(j<8)%nat -> Rounds.view 80 (input t j)=Spec.compress (h j) (Loader.load_block (messages entry j) block).

(* Padding reads the three trailer rows. Feed-forward reads the eight
   chaining rows below them. The round loop reads the 80 constant words. *)
Definition reads stack table x := within stack 704 x || within (table+192) 640 x.
Definition permissions (code:list Z) a stack table:=CoreRounds.G.Permissions
 (within a (Z.of_nat(length code))) (reads stack table).

Theorem compress pc code ro rom slide entry s h block : length rom=832%nat ->
 encoded_at code 732 Image.padding_ops -> CompressionEntry.linked pc code ro -> CoreFeed.native pc code ro rom ->
 let a:=slide+pc in let table:=slide+ro in let pol:=CallFrame.policy entry in
 CallFrame.placement entry a code table -> loaded entry a code -> loaded entry table rom -> CallFrame.sources entry s ->
 reg s RSP=CoreSetup.stack entry -> reg s RSI=Z.of_nat block -> chain h s -> BlockInput.metadata (messages entry) s ->
 BlockInput.marked_words (messages entry) block s -> rip s=w64(a+732) ->
 exists n t,CoreRounds.G.run (permissions code a (reg s RSP) table) pol n s=Some t /\ rip t=w64(a+Z.of_nat(CoreFeed.offset+length CoreFeed.bytes)) /\ state_after entry s t h block.
Proof.
 intros Size Link Spills Feed a table pol Layout C R Source SP Count Chain Fields Words IP.
 destruct (CallFrame.images _ _ _ _ Layout _ _ Size C R Source) as [Code ROM].
 destruct (Frame.image_fits _ _ _ _ Layout) as [Text [Literal _]].
 destruct (proj1 Text) as [Lo Hi];destruct (proj1 Literal) as [TL TH].
 pose proof (Frame.stack_fits _ _ _ _ Layout) as [SL SH];change (0<=CoreSetup.stack entry-8) in SL.
 change (reg entry RSP+8<2^64) in SH.
 pose proof (CallFrame.stack_below entry) as Below;unfold CoreSetup.bp in Below.
 assert (Align:reg s RSP mod 64=0) by (rewrite SP;apply CallFrame.stack_aligned).
 destruct (Padding.insert a code s Link Code Lo Hi IP Align ltac:(lia)) as (p & Pad & At & Result).
 pose proof Result as [Gp [Mp [_ Values]]].
 set (perm:=permissions code a (reg s RSP) table).
 assert (Run:CoreRounds.G.run perm pol 5 s=Some p).
 { eapply (run_weaken (CoreRounds.G.Permissions (within a (Z.of_nat(length code))) (within (Padding.slot s 512) 192)) perm CoreInitial.readonly pol);[intros x Bad;discriminate Bad| | |exact Pad].
   - intros x H;exact H.
   - intros x H;apply orb_true_iff;left;unfold Padding.slot in H;unfold within in *.
     apply andb_true_iff in H as [L U];apply Z.leb_le in L;apply Z.ltb_lt in U.
     apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia. }
 assert (Top:reg p RSP=reg s RSP) by (unfold reg;now rewrite Gp).
 assert (CP:loaded p a code) by (intros i I;unfold byte;rewrite Mp;apply Code,I).
 assert (Protect:forall x,a<=x<a+Z.of_nat(length code) -> writable pol x=false)
   by (apply (CallFrame.immutable _ _ _ Text)).
 destruct (CompressionEntry.enter pc code ro slide pol p Spills CP Lo Hi TL TH Protect ltac:(now rewrite Top) ltac:(lia)
   ltac:(intros x X;apply CallFrame.writable_at;left;change (CoreSetup.stack entry-8<=x<reg entry RSP);lia) At)
   as (u & Enter & PC & Table & Limit & G & V & K & Saved & Outside).
 pose proof (run_erases _ _ _ _ _ Enter) as SavedBytes.
 assert (CU:loaded u a code) by (eapply Images.loaded_after;[exact SavedBytes|exact CP|intros i I;apply Protect;lia]).
 assert (RU:loaded u table rom).
 { eapply Images.loaded_after;[exact SavedBytes|intros i I;unfold byte;rewrite Mp;apply ROM,I|].
   intros i I;apply (CallFrame.immutable _ _ _ Literal);rewrite Size in I;lia. }
 assert (Lengths:forall j,(j<8)%nat -> (64<=length(messages entry j))%nat) by (intros;unfold messages;rewrite Output.challenge_size;lia).
 assert (Active:forall j r,(j<8)%nat -> (r<8)%nat -> lane p (16+r)%nat j=lane s (16+r)%nat j).
 { intros j r J B;rewrite Values by lia;unfold Padding.padded;rewrite (proj2 (Nat.eqb_neq (16+r) 14) ltac:(lia)),(proj2 (Nat.eqb_neq (16+r) 15) ltac:(lia));reflexivity. }
 destruct (Feed slide u h (fun j=>Loader.load_block (messages entry j) block) CU Lo Hi TL ltac:(rewrite Size;exact TH)
    RU Table Limit PC) as (n & t & RoundsRun & End & [Mt [Kt Gt]] & Math).
 - intros j J;apply agree;[exact J| |].
   + intros k r L B;unfold lane;rewrite V;fold (lane p (16+r)%nat k);now rewrite Active,Chain by assumption.
   + intros r B;unfold input,lane;rewrite V;apply (BlockInput.parsed _ _ _ _ Lengths Count Fields Words Result);assumption.
 - rewrite G by discriminate;lia.
 - intros j r J B;rewrite Saved,Active,Chain by assumption;reflexivity.
 - exists (5+(10+n))%nat,t;split.
   + eapply run_append;[exact Run|];eapply run_append.
     * eapply (run_weaken_reads _ (fun _=>false));[intros x Bad;discriminate Bad|exact Enter].
     * eapply (run_weaken (CoreFeed.permissions code a (table+192) (reg u RSP)) perm CoreCompression.readonly pol);
         [intros x Bad;discriminate Bad|intros x H;exact H| |exact RoundsRun].
       intros x H;change (within (table+192) 640 x || within (reg u RSP) 512 x=true) in H.
       change (reads (reg s RSP) table x=true);unfold reads;apply orb_true_iff in H as [KeyRead|StackRead].
       -- now rewrite KeyRead,orb_true_r.
       -- rewrite G,Top in StackRead by discriminate;apply orb_true_iff;left;unfold within in *.
          apply andb_true_iff in StackRead as [L U];apply Z.ltb_lt in U.
          apply andb_true_iff;split;[exact L|apply Z.ltb_lt;lia].
   + split;[exact End|split].
     * intros g A B;rewrite Gt,G by assumption;unfold reg;now rewrite Gp.
     * split;[intros x X;unfold byte;rewrite Mt;change (byte u x=byte s x);rewrite Outside by (now rewrite Top);
           unfold byte;now rewrite Mp|split;[|exact Math]].
       intros j;unfold kbit;rewrite Kt,K;apply (BlockInput.masks _ _ _ _ Count Fields Words Result).
Qed.
