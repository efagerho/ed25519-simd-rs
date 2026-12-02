(* K5 records which lanes have another block. The last iteration restores
   the caller's frame and returns. A live iteration falls through to INC. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits Instr State Encode Step.
From Machine.core.theory Require Import Basics Program Memory Reads BitWords Permissions.
From Ed25519Simd.Sha512Challenge Require FrameReturn MaskBranch.
From Ed25519Simd.Sha512Challenge Require Import RowDispatch.
From Ed25519Simd.Sha512Challenge Require Image CoreTail RowReturn.
Import ListNotations. Local Open Scope Z_scope.

Definition start := Eval vm_compute in pos Image.Next.
Definition exit := Eval vm_compute in pos Image.Return.
Definition increment := (start+6)%nat.
Definition branch := MaskBranch.ops 5 start exit.
Definition linked code := RowReturn.linked_at code Image.Next branch /\
 RowReturn.linked_at code Image.Return FrameReturn.epilogue.
Definition pending s := MaskBranch.value s 5.
Local Opaque Guard.run.

Local Lemma branch_offset : pos Image.Next=start.
Proof. vm_compute;reflexivity. Qed.

Lemma select code origin s : RowReturn.linked_at code Image.Next branch ->
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat start) ->
 exists t, Guard.run (permissions code origin (fun _=>false)) CoreTail.no_stores 2 s=Some t /\
 rip t=w64(origin+Z.of_nat(if pending s=?0 then exit else increment)) /\
 (forall g,reg t g=reg s g) /\ (forall a,byte t a=byte s a) /\ (forall z j,lane t z j=lane s z j) /\
 forall k j,kbit t k j=kbit s k j.
Proof.
 intros Link Map Lo Hi PC;unfold RowReturn.linked_at in Link;rewrite branch_offset in Link.
 destruct (MaskBranch.select code origin start exit 5 s (fun _=>false) CoreTail.no_stores
   ltac:(lia) Link Map Lo Hi ltac:(reflexivity) PC) as [t [Run Rest]].
 exists t;split;[exact Run|exact Rest].
Qed.

Local Transparent Guard.run.

Definition completed code := forall origin s,
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat start) -> reg s RBP+16<=2^64 ->
 (forall j,(j<16)%nat -> kbit s 5 j=false) ->
 exists t,Guard.run (permissions code origin (within (reg s RBP) 16)) CoreTail.no_stores 6 s=Some t /\
 FrameReturn.returned s t.

Theorem finished code : linked code -> completed code.
Proof.
 intros [Link [Room [Bytes _]]] origin s Map Lo Hi PC Stack None.
 destruct (select _ _ _ Link Map Lo Hi PC) as [u [Test [At [G [M _]]]]].
 assert (Zero:pending s=0) by (apply bits_value_zero,None).
 rewrite Zero,Z.eqb_refl in At.
 assert (MapU:loaded u origin code) by (intros i I;rewrite M;exact (Map i I)).
 destruct (FrameReturn.linked code origin exit u Room Bytes MapU Lo Hi At ltac:(rewrite G;exact Stack))
   as [t [Ret [Back [Top [BP [Other Mem]]]]]].
 exists t;split.
 - rewrite G in Ret;eapply (run_append _ _ 2 4 _ u);[|exact Ret].
   eapply (run_weaken_reads _ (fun _=>false));[intros x H;discriminate H|exact Test].
 - unfold FrameReturn.returned. rewrite G in Back,BP,Top;rewrite (load_ext _ u s _ (fun _ _=>M _)) in Back;rewrite (load_ext _ u s _ (fun _ _=>M _)) in BP.
   split;[exact Back|split;[exact Top|split;[exact BP|split;[|intro;now rewrite Mem,M]]]].
   intros g S B;rewrite Other by assumption;apply G.
Qed.

From Machine.core Require Decode.
From Machine.core.theory Require Calls Images BlockWalk Policy.
From Ed25519Simd.Sha512Challenge Require MixedRows RowLoader RowFrame RowCall.

Definition call_site := (increment+3)%nat.
Definition resume := Eval vm_compute in pos Image.AfterLower.
Definition rows := RowCall.rows.
Definition block := Eval vm_compute in pos Image.Block.
Definition call_rel := Z.of_nat rows-Z.of_nat resume.
Definition jump_rel := Z.of_nat block-(Z.of_nat resume+5).
Definition advances code :=
 (start+19<=length code)%nat /\
 Decode.decode (skipn increment code)=Some(3%nat,INC W64 RSI) /\
 Decode.decode (skipn call_site code)=Some(5%nat,CALL call_rel) /\
 Decode.decode (skipn resume code)=Some(5%nat,JMP false jump_rel).

(* Describe the row input in terms of the branch-entry state. The internal
   CALL can overwrite precisely the eight bytes below its incoming RSP. *)
Definition stack_policy := RowCall.stack_policy.
Definition pushed origin s := RowCall.pushed s (origin+Z.of_nat resume).
Definition continuing code := forall origin s,
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat start) -> pending s<>0 -> 8<=reg s RSP ->
 (forall i,(i<length code)%nat -> writable (stack_policy s) (origin+Z.of_nat i)=false) ->
 reg s R11+64<=2^64 -> reg s R8+64<2^64 ->
 (forall j,(j<8)%nat -> MixedRows.fits (pushed origin s) j) ->
 exists n t,Guard.run (permissions code origin (RowCall.reads s (origin+Z.of_nat resume)))
   (stack_policy s) n s=Some t /\ rip t=w64(origin+Z.of_nat block) /\
   reg t RSI=w64(reg s RSI+1) /\ reg t RSP=reg s RSP /\ reg t R8=w64(reg s R8+64) /\
   (forall a,byte t a=byte (pushed origin s) a) /\
   (forall j i,(j<8)%nat -> (i<64)%nat -> vbyte (lane t (8+j)%nat) i=row (pushed origin s) j i) /\
   (forall z k,((z<8)%nat \/ (16<=z<24)%nat) -> lane t z k=lane s z k) /\
   (forall g,RowFrame.saved g -> g<>R8 -> g<>RSI -> reg t g=reg s g).

Theorem next_block code : RowReturn.linked_at code Image.Next branch -> advances code ->
 RowLoader.native code -> continuing code.
Proof.
 intros Link [Room [Inc [Call Jump]]] Loader origin s Map Lo Hi PC Live Stack Apart Lengths Offset Bounded.
 destruct (select _ _ _ Link Map Lo Hi PC) as [u [Test [At [G [M [V _]]]]]].
 rewrite (proj2 (Z.eqb_neq _ _) Live) in At.
 set (pol:=stack_policy s).
 set (perm:=permissions code origin (RowCall.reads s (origin+Z.of_nat resume))).
 assert (Sub:Policy.includes pol CoreTail.no_stores) by (intros x Bad;discriminate Bad).
 assert (First:Guard.run perm pol 2 s=Some u).
 { eapply (run_weaken (permissions code origin (fun _=>false)) perm _ _ _ Sub);
     [auto|intros x Bad;discriminate Bad|exact Test]. }
 assert (Range:origin+Z.of_nat start+19<=2^64).
 { apply Nat2Z.inj_le in Room;rewrite Nat2Z.inj_add in Room;lia. }
 assert (A:Z.of_nat increment=Z.of_nat start+6) by (unfold increment;now rewrite Nat2Z.inj_add).
 assert (C:Z.of_nat call_site=Z.of_nat increment+3) by (unfold call_site;now rewrite Nat2Z.inj_add).
 assert (R:Z.of_nat resume=Z.of_nat call_site+5) by reflexivity.
 assert (MapU:loaded u origin code) by (intros i I;rewrite M;exact (Map i I)).
 rewrite w64_small in At by lia.
 set (count:=w64(reg u RSI+1)).
 set (v:=with_pc (set_zf (set_reg u RSI count) (Some(count=?0))) (origin+Z.of_nat call_site)).
 assert (Add:Guard.step perm pol u=Some v).
 { unfold perm,permissions;rewrite (in_image _ pol u origin code increment _ _ Lo Hi MapU At Inc ltac:(lia) eq_refl),At.
   replace (origin+Z.of_nat increment+Z.of_nat 3) with (origin+Z.of_nat call_site) by lia;reflexivity. }
 assert (VPC:rip v=origin+Z.of_nat call_site) by (apply w64_small;lia).
 assert (VG:forall g,g<>RSI -> reg v g=reg s g).
 { intros g N;unfold v,set_zf;autorewrite with reads;rewrite ?reg_set_reg_other by congruence;apply G. }
 assert (Slot:Calls.slot v=Calls.slot s) by (unfold Calls.slot;now rewrite VG by discriminate).
 assert (MapV:loaded v origin code) by exact MapU.
 assert (PolicyV:RowCall.stack_policy v=pol) by (unfold pol,stack_policy,RowCall.stack_policy;now rewrite Slot).
 assert (MV:forall x,byte (RowCall.pushed v (origin+Z.of_nat resume)) x=byte (pushed origin s) x)
   by (apply RowCall.pushed_same;[exact Slot|exact M]).
 assert (Arg:forall j,(MixedRows.fits (RowCall.pushed v (origin+Z.of_nat resume)) j <-> MixedRows.fits (pushed origin s) j) /\
   forall i,row (RowCall.pushed v (origin+Z.of_nat resume)) j i=row (pushed origin s) j i).
 { apply RowCall.inputs;[exact MV|apply VG|apply VG|apply VG];discriminate. }
 assert (LinkCall:RowCall.linked code call_site resume).
 { split;[change (start+14<length code)%nat;lia|split;[reflexivity|exact Call]]. }
 destruct (RowCall.call_return code _ _ origin v LinkCall Loader MapV Lo Hi
   ltac:(rewrite VPC;apply eq_sym,w64_small;lia) ltac:(rewrite VG by discriminate;exact Stack)
   ltac:(rewrite PolicyV;exact Apart) ltac:(rewrite VG by discriminate;exact Lengths)
   ltac:(rewrite VG by discriminate;exact Offset) ltac:(intros j J;apply (Arg j),Bounded,J))
   as (n & back & Run & Return & Top & Off & Mem & Regs & Vec & Words).
 rewrite PolicyV in Run.
 assert (RunHere:Guard.run perm pol n v=Some back).
 { eapply (run_weaken_reads _ (RowCall.reads v (origin+Z.of_nat resume)));[|exact Run].
   intro x;rewrite (RowCall.same_reads s v _ Slot MV ltac:(apply VG;discriminate)
     ltac:(apply VG;discriminate) ltac:(apply VG;discriminate));auto. }
 assert (MapBack:loaded back origin code)
   by (eapply Images.loaded_after;[exact (run_erases _ _ _ _ _ RunHere)|exact MapV|exact Apart]).
 set (t:=with_pc back (origin+Z.of_nat block)).
 assert (Again:Guard.step perm pol back=Some t).
 { unfold perm,permissions;rewrite (in_image _ pol back origin code resume _ _ Lo Hi MapBack Return Jump ltac:(lia) eq_refl),Return.
   cbn [exec];unfold t,jump_rel;replace (origin+Z.of_nat resume+Z.of_nat 5+(Z.of_nat block-(Z.of_nat resume+5)))
     with (origin+Z.of_nat block) by ring;reflexivity. }
 exists (2+(1+(n+1)))%nat,t;split.
 - eapply run_append;[exact First|]. eapply (run_append perm pol 1);[cbn [Guard.run];now rewrite Add|].
   eapply run_append;[exact RunHere|cbn [Guard.run];now rewrite Again].
 - unfold t;split;[reflexivity|]. repeat rewrite reg_with_pc. split.
   + rewrite Regs by (unfold RowFrame.saved;intuition discriminate).
     unfold v,set_zf;autorewrite with reads;rewrite ?reg_set_reg_same;unfold count;rewrite G;apply w64_idem.
   + split;[rewrite Top,VG by discriminate;reflexivity|].
     split;[rewrite Off,VG by discriminate;reflexivity|]. split;[intro x;exact (eq_trans (Mem x) (MV x))|]. split.
     * intros j i J I;change (vbyte (lane back (8+j)%nat) i=row (pushed origin s) j i);rewrite Words by assumption;apply Arg.
     * split.
       -- intros z k Z;rewrite lane_with_pc,Vec by lia;change (lane u z k=lane s z k);apply V.
       -- intros g Saved E Cnt;rewrite reg_with_pc;destruct (gpr_eqb g RSP) eqn:Is.
          ++ apply gpr_eqb_eq in Is;subst;now rewrite Top,VG by discriminate.
          ++ rewrite Regs,VG;auto;intro Eq;subst;discriminate Is.
Qed.
