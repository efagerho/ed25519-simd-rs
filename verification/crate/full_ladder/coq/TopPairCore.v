(* First radix-256 round: the three call instructions and the three RETs
   connect to the same physical registers, lanes, opmasks and memory. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.cursors.WordSemantics
 sym.regions.FlatMemory sym.regions.ByteMemory core.theory.WriteTrace sym.cursors.LinkedCalls.
From Machine.core Require Bits State Step.
From Machine.core.theory Require BlockWalk BlockAccess Permissions.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.FetchSim.
From Ed25519Simd.LadderStep Require Import Callees.
From Ed25519Simd.LadderStep Require PointTraceCore.
From Ed25519Simd.FullLadder Require Import LinkedBytes Audit.
From Ed25519Simd.FullLadder Require TopPoint TopCall TopPair.
Module G := Machine.core.Access.
Import ListNotations. Local Open Scope Z_scope.

Section Round.
Variables (slide:Z) (entry:cpu) (pol:State.policy) (bank:nat->nat->bool).
Hypothesis Place:placement slide entry.
Hypothesis Loan:forall x,TopPair.allowed entry x -> State.writable pol x=true.
Local Notation pt:=(TopPair.point entry).
Local Notation base:=(base_of entry).
Definition at_state p c:=State.rip c=Bits.w64(ip p) /\ related (machine p) (carry p) bank c.

Local Notation origin:=(slide+entry_pc).
Local Notation raw:=[(0,symbol_bytes)].
Local Notation permissions := (Audit.permissions slide entry).
Local Definition push_policy:=State.Policy (Permissions.within (base-8) 8).

(* Decode up to and including the CALL. All three prefixes set arguments
   in registers and write the return slot. None reads a data operand. *)
Local Lemma prefix k : exists code,
 BlockWalk.decode_block (length(TopCall.code k)) raw (TopCall.start k)=Some code /\
 length code=length(TopCall.code k) /\
 Forall (fun ni=>forall s next,G.operand_reads s (snd ni) next=[]) code.
Proof.
 destruct k. all: eexists; split; [vm_compute;reflexivity|]; split; [reflexivity|]; repeat constructor.
Qed.

Local Lemma checked_push k c v : Images.images_ok origin raw c ->
 State.rip c=Bits.w64(origin+TopCall.start k) ->
 Step.run push_policy (length(TopCall.code k)) c=Some v ->
 G.run permissions pol (length(TopCall.code k)) c=Some v.
Proof.
 intros Im PC Run;destruct (prefix k) as (ops & Dec & Len & Reads).
 rewrite <-Len in Run|-*.
 eapply Permissions.run_weaken with (small:=permissions) (inner:=push_policy);try (intros;assumption).
 - intros x H;apply Loan;right;apply Permissions.within_spec in H;lia.
 - eapply (BlockAccess.run_checked _ _ origin raw);[| |exact Im|exact PC|exact Dec|now apply BlockAccess.without_reads|exact Run].
   + intros off bs [Eq|[]] j J;injection Eq as <- <-;rewrite Z.add_0_r.
     apply Bool.not_true_is_false;intro Own;apply Permissions.within_spec in Own.
     apply (TopPair.outside_image _ _ _ _ Place (or_introl eq_refl) (origin+Z.of_nat j) ltac:(lia)).
     right;lia.
   + intros off bs [Eq|[]] j J;injection Eq as <- <-;rewrite Z.add_0_r.
     eapply BlockAccess.image_member;[left;reflexivity|lia].
Qed.

Lemma call k p q c : TopPair.ready slide entry p -> ip p=origin+TopCall.start k -> TopPoint.result slide k pt base p q ->
 at_state p c -> exists n t,G.run permissions pol n c=Some t /\ at_state q t.
Proof.
 intros Ready Start Result [PC R];destruct (TopPoint.invocation _ _ _ _ _ _ Result) as (u & Run & E & Leaf & CF).
 destruct (TopPair.code _ _ _ Ready) as [Code Leaves].
 pose proof (TopCall.stores _ _ _ _ _ _ E) as L.
 assert (Slot:forall x,base-8<=x<base -> State.writable push_policy x=true)
   by (intros x X;apply Permissions.within_spec;lia).
 destruct (FetchSim.segment_sim push_policy (fun x=>base-8<=x<base) Slot (slide+entry_pc) symbol_bytes
   (length(TopCall.code k)) p u bank c) as [v [Into [After IP]]].
 - exact (proj1(loaded_images _ _ Place _ _ (or_introl eq_refl))).
 - intros x Inside H;apply (TopPair.outside_image _ _ _ _ Place (or_introl eq_refl) x Inside);right;lia.
 - exact Run.
 - intros ws H;rewrite L in H;apply app_inv_head in H;subst ws.
   constructor;[intros x X;change(base-8<=x<base-8+8) in X;lia|constructor].
 - exact Code.
 - exact (TopPair.words _ _ _ Ready).
 - exact R.
 - exact PC.
 - assert (Im:Images.images_ok origin raw c).
   { intros off bs [Eq|[]];injection Eq as <- <-;rewrite Z.add_0_r;split.
     - exact (rd_image (TopPair.words _ _ _ Ready) R Code).
     - exact (proj1(loaded_images _ _ Place _ _ (or_introl eq_refl))). }
   pose proof (checked_push k c v Im (eq_trans PC (f_equal Bits.w64 Start)) Into) as Push.
   assert (Maps:forall key,mapped (mem(machine u)) (slide+TopCall.target key) (TopPoint.bytes key)).
   { intros key i J;rewrite (TopCall.pushed _ _ _ _ _ _ E);unfold store_word;rewrite write_outside;[apply Leaves,J|].
     assert (Member:In (TopCall.target key,Z.of_nat(length(TopPoint.bytes key))) images)
       by (destruct key;[do 3 right;left|do 4 right;left|do 4 right;left];reflexivity).
     pose proof (TopPair.outside_image _ _ _ _ Place Member (slide+TopCall.target key+Z.of_nat i) ltac:(lia)) as Away.
     intro X;apply Away;right;lia. }
   destruct (TopCall.arguments _ _ _ _ _ _ E) as [SP [Pt _]].
   destruct (PointTraceCore.invoke _ _ _ _ _ _ _ _ _ _ _ _ pol Leaf After IP
     (Maps TopCall.Four) (Maps TopCall.Affine)) as (n & t & Steps & End & Out).
   + intros x H;apply Loan;unfold callee_writable in H;rewrite Pt,SP in H;unfold TopPair.allowed,TopPoint.region;lia.
   + exists (length(TopCall.code k)+n)%nat,t;split.
     * eapply Permissions.run_append;[exact Push|]. eapply Permissions.run_weaken_permissions;[| |exact Steps].
       -- apply leaf_fetch.
       -- apply leaf_read;lia.
     * split;[exact End|now rewrite CF].
Qed.

Theorem simulate p q c : TopPair.ready slide entry p -> ip p=slide+entry_pc+768 -> at_state p c ->
 TopPair.calls slide entry p q -> exists n t,G.run permissions pol n c=Some t /\ at_state q t.
Proof.
 intros Ready PC At (d & a & D & F & E).
 destruct (call TopCall.Four _ _ _ Ready PC D At) as (i & u & R & A).
 pose proof (TopPair.next_ready _ _ _ _ _ Place Ready D) as Rd.
 destruct (call TopCall.Affine _ _ _ Rd (TopPoint.at_next _ _ _ _ _ _ D) F A) as (j & v & S & B).
 pose proof (TopPair.next_ready _ _ _ _ _ Place Rd F) as Ra.
 destruct (call TopCall.Even _ _ _ Ra (TopPoint.at_next _ _ _ _ _ _ F) E B) as (k & t & T & End).
 exists (i+j+k)%nat,t;split;[eapply Permissions.run_append;[eapply Permissions.run_append; eassumption|exact T]|exact End].
Qed.
End Round.
