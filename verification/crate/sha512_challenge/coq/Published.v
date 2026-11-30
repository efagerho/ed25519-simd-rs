(* At the publishing branch, finish exactly the lanes whose final block
   just ran. Previously published digests are read from the same memory. *)
From Coq Require Import List ZArith NArith Bool Strings.Byte Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Memory Program Access BlockWalk.
From Machine.core.theory Require Policy.
From Machine Require sym.cursors.StateView.
From SHA512 Require Spec Facts BlockWords.
From Ed25519Simd.Sha512Challenge Require Stream CompressBlock CallFrame CoreSetup FirstBlock CorePublish
 CoreFeed Frame Output Block BlockInput Loader Lanes LoopControl RowFrame.
Local Open Scope Z_scope.

Definition location s r j b:=reg s RDI+64*Z.of_nat r+8*Z.of_nat j+Z.of_nat b.
Definition written s blocks t:=forall j r b,(j<8)%nat -> (r<8)%nat -> (b<8)%nat ->
 (Loader.last_block (CompressBlock.messages s j)<blocks)%nat ->
 byte t (location s r j b)=Z.of_N(Byte.to_N (nth (8*r+b) (Spec.sha512 (CompressBlock.messages s j)) x00)).
Definition output s x:=reg s RDI<=x<reg s RDI+512.
Lemma in_output s r j b : (r<8)%nat -> (j<8)%nat -> (b<8)%nat -> output s (location s r j b).
Proof. unfold output,location;intros;lia. Qed.
Lemma preserved s n u t : written s n u -> (forall x,output s x -> byte t x=byte u x) -> written s n t.
Proof. intros Old Keep j r b J R B Done;rewrite Keep by (apply in_output;assumption);now apply Old. Qed.
Lemma disjoint s a code ro x : CallFrame.placement s a code ro -> output s x ->
 x<CoreSetup.stack s-8 \/ reg s RSP+8<=x.
Proof.
 intros Layout X;pose proof (proj2 (Frame.out_fits _ _ _ _ Layout)) as D.
 change (ByteRanges.disjoint (reg s RDI) 512 (CoreSetup.stack s-8) (reg s RSP-CoreSetup.stack s+16)) in D.
 unfold ByteRanges.disjoint in D;unfold output in X;lia.
Qed.
Lemma octet_value x b : 0<=x<256 -> Spec.low_byte (Z.to_N x)=b -> x=Z.of_N(Byte.to_N b).
Proof.
 intros X <-;rewrite Facts.low_byte_value,N.mod_small,Z2N.id;try lia.
Qed.
Definition native pc code ro rom:=forall slide entry s b,let a:=slide+pc in let table:=slide+ro in
 CallFrame.placement entry a code table -> loaded entry a code -> loaded entry table rom -> CallFrame.sources entry s ->
 Stream.hashed entry b s -> written entry b s -> rip s=w64(a+Z.of_nat CorePublish.start) ->
 exists n t,CoreRounds.G.run (CallFrame.permissions entry code a table) (CallFrame.policy entry) n s=Some t /\ rip t=w64(a+Z.of_nat LoopControl.start) /\
 Stream.hashed entry b t /\ written entry (S b) t.

Theorem publish pc code ro rom : length rom=832%nat -> CorePublish.native pc code ro rom -> native pc code ro rom.
Proof.
 intros Size Publish slide entry s b a table Layout Text Data Source [Fr [Count [Off [Chain Masks]]]] Old IP.
 destruct (CallFrame.images _ _ _ _ Layout _ _ Size Text Data Source) as [Code ROM].
 destruct (Frame.image_fits _ _ _ _ Layout) as [Image [[[LL LH] _] Align]];destruct(proj1 Image) as [Lo Hi].
 destruct (proj1 (Frame.out_fits _ _ _ _ Layout)) as [DL DH].
 assert (Dst:reg s RDI=reg entry RDI) by (apply (CallFrame.caller_registers _ _ Fr);left;reflexivity).
 assert (Dest:CorePublish.dest s=reg entry RDI) by exact Dst.
 assert (Sub:Policy.includes (CallFrame.policy entry) (CorePublish.policy s)).
 { intros x X;apply CallFrame.writable_at;right;change (within (CorePublish.dest s) 512 x=true) in X.
   rewrite Dest in X;unfold within in X;apply andb_true_iff in X as [A B];apply Z.leb_le in A;now apply Z.ltb_lt in B. }
 destruct (Publish slide s Code Lo Hi LL ltac:(lia) Align ROM ltac:(rewrite Dest;exact DH)
   ltac:(intros x X;apply Bool.not_true_is_false;intro Y;pose proof (Sub x Y);
     pose proof (CallFrame.immutable _ _ _ Image x X);congruence) IP)
   as (t & Published & End & G & K & V & Store).
 pose proof (run_erases _ _ _ _ _ Published) as Run;exists (CorePublish.steps s),t.
 split.
 { eapply (run_weaken (RowDispatch.permissions code a (within table 64)) _ _ _ _ Sub);
     [intros x X;exact X| |exact Published].
   intros x X;eapply CallFrame.table_read;[| |exact X];lia. }
 split;[exact End|split].
 - split.
   + eapply CallFrame.transfer;[exact Fr|intros;unfold reg;now rewrite G|].
     intros x Slot;unfold byte;rewrite (Policy.run_confined _ _ _ _ Run x);[reflexivity|].
     apply Bool.not_true_is_false;intro Hit;change (within (CorePublish.dest s) 512 x=true) in Hit;
       rewrite Dest in Hit;unfold within in Hit;apply andb_true_iff in Hit as [Low High];apply Z.leb_le in Low;apply Z.ltb_lt in High.
     pose proof (disjoint _ _ _ _ _ Layout (conj Low High)) as Away;pose proof (CallFrame.stack_below entry).
     unfold CallFrame.saved_slot,CoreSetup.bp in *;lia.
   + split;[unfold reg;now rewrite G|split;[unfold reg;now rewrite G|split]].
     * intros j r J R;rewrite V by lia;apply Chain;assumption.
     * intros j;unfold kbit;rewrite K;apply Masks.
 - intros j r k J R B Done;specialize (Store r j k R J B).
   unfold CorePublish.at_word in Store;rewrite Dest in Store;fold (location entry r j k) in Store.
   rewrite (proj1(Masks j)),(proj2(Nat.ltb_lt j 8) J),(proj2(Nat.ltb_lt r 8) R) in Store;cbn [andb] in Store;rewrite Store.
   destruct (Nat.eqb_spec b (Loader.last_block (CompressBlock.messages entry j))) as [At|Earlier];[|apply Old;try assumption;lia].
   rewrite Chain by assumption. apply octet_value;[unfold byte_of;apply Z.mod_pos_bound;lia|].
   rewrite BlockInput.word_octet by (try exact B;lia);rewrite N2Z.id.
   unfold Stream.hash.
   rewrite <- (Lanes.prefix_digest (CompressBlock.messages entry j)) by (unfold CompressBlock.messages;rewrite Output.challenge_size;lia).
   unfold Spec.digest_bytes;rewrite BlockWords.encoded_word_octet by (cbn [length];lia);now rewrite At.
Qed.
