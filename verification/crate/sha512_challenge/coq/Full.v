(* One run from the SysV SHA entry to its RET. Induction uses the largest
   final-block index of the eight original inputs. Each lane can publish its
   digest on a different iteration. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Program BlockWalk.
From Ed25519Simd.Sha512Challenge Require CallFrame CoreSetup Frame FirstBlock Stream Published NextBlock
 Returned LoopControl CorePublish CompressBlock Lanes Loader.
Local Open Scope Z_scope.

Definition native pc code ro rom:=forall slide s,let a:=slide+pc in let table:=slide+ro in
 CallFrame.placement s a code table -> loaded s a code -> loaded s table rom -> rip s=w64 a ->
 exists n t,CoreTail.Guard.run (CallFrame.permissions s code a table) (CallFrame.policy s) n s=Some t /\ Returned.result s t.

Theorem complete pc code ro rom : FirstBlock.native pc code ro rom -> Stream.advances pc code ro rom ->
 Published.native pc code ro rom -> NextBlock.native pc code ro rom -> LoopControl.completed code ->
 native pc code ro rom.
Proof.
 intros Initial Advance Publish Next Finish slide entry a table Layout Text ROM IP.
 set (pol:=CallFrame.policy entry).
 set (perm:=CallFrame.permissions entry code a table).
 set (last:=Lanes.maximum (CompressBlock.messages entry)).
 assert (Iterate:forall fuel b s n,(last-b<=fuel)%nat -> CoreTail.Guard.run perm pol n entry=Some s ->
   Stream.ready entry b s -> Published.written entry b s -> rip s=w64(a+732) ->
   exists m final,CoreTail.Guard.run perm pol m s=Some final /\ Returned.result entry final).
 { induction fuel as [fuel IH] using lt_wf_ind;intros b s n Fuel Prefix Ready Old At.
   destruct (Advance slide entry s b Layout Text ROM (CallFrame.after _ _ _ Prefix) Ready At)
     as (c & h & Crunch & Branch & Hash & Out).
   assert (ToH:CoreTail.Guard.run perm pol (n+c) entry=Some h) by (eapply Permissions.run_append;eassumption).
   assert (Prior:Published.written entry b h) by (apply (Published.preserved _ _ _ _ Old);intros x X;
     pose proof(Published.disjoint _ _ _ _ _ Layout X) as Away;pose proof(CallFrame.stack_below entry);
     pose proof(proj1(CallFrame.stack_frame _ _ (proj1 Ready))) as SP;apply Out;unfold CoreSetup.bp in *;lia).
   destruct (Publish slide entry h b Layout Text ROM (CallFrame.after _ _ _ ToH) Hash Prior Branch)
     as (p & u & Written & End & HU & Digests).
   assert (ToU:CoreTail.Guard.run perm pol (n+c+p) entry=Some u) by (eapply Permissions.run_append;eassumption).
   destruct (Z.eq_dec (LoopControl.pending u) 0) as [Zero|More].
   - destruct (Returned.finish entry u b a code table _ Finish Layout Text ToU HU Digests End Zero)
       as (final & Ret & Correct);exists (c+(p+6))%nat,final;split;
       [eapply Permissions.run_append;[exact Crunch|eapply Permissions.run_append;eassumption]|exact Correct].
   - assert (Remaining:(b<last)%nat) by
       (destruct HU as [_ [_ [_ [_ Mask]]]];apply (Returned.pending_bound _ _ _ Mask More)).
     destruct (Next slide entry u b Layout Text ROM (CallFrame.after _ _ _ ToU) HU Digests Remaining End More)
       as (k & v & Reload & Again & RV & Published).
     assert (ToV:CoreTail.Guard.run perm pol (n+c+p+k) entry=Some v) by (eapply Permissions.run_append;eassumption).
     destruct (IH (last-S b)%nat ltac:(lia) (S b) v _ ltac:(lia) ToV RV Published Again) as (m & final & Tail & Correct).
     exists (c+(p+(k+m)))%nat,final;split;[eapply Permissions.run_append;[exact Crunch|eapply Permissions.run_append;[exact Written|eapply Permissions.run_append;eassumption]]|exact Correct]. }
 destruct (Initial slide entry Layout Text ROM IP) as (n & s & Start & At & First).
 destruct (Iterate last 0%nat s n ltac:(lia) Start (Stream.begin_stream _ _ First) ltac:(intros j r b J R B N;lia) At)
   as (m & final & Tail & Correct).
 exists (n+m)%nat,final;split;[eapply Permissions.run_append;eassumption|exact Correct].
Qed.
