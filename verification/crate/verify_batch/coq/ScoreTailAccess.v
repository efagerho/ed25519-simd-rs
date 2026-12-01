(* The ZIP-215 scorer restores the six saved registers before tail-calling
   scatter. The caller return word remains on the stack for scatter. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun.
From Machine.core Require Import Instr State.
From Machine.core Require Bits Step.
From Machine.core.theory Require Permissions Basics BlockAccess BlockWalk Policy Reads.
From Machine Require sym.cursors.CursorProgram sym.cursors.Related.
From Ed25519Simd.VerifyBatch Require Import Policy Return.
From Ed25519Simd.VerifyBatch Require LinkedCore ScoreTail.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition restore:=Eval vm_compute in
 match BlockWalk.decode_block 7 [(0,ScoreSetup.code Zip215)] (ScoreTail.start Zip215) with
 | Some ops=>ops | None=>[] end.

Lemma restore_reads read writes o off top delta c : reg c RBP=top-8 -> 48<=top<2^64 ->
 (forall a,top-48<=a -> a+8<=top -> G.span_ok read a 8=true) ->
 BlockAccess.reads read writes o off (restore++[(5%nat,JMP false delta)]) c.
Proof.
 intros BP Fit Slots;split;[intros ? ? []|intros u E].
 assert (SP:reg u RSP=top-48).
 { apply Policy.some_inj in E;subst u;rewrite Reads.reg_with_pc,Reads.reg_set_reg_same.
   unfold Step.ea;cbn [Instr.tuple Step.disp_value];rewrite Basics.w64_idem,BP,Basics.w64_small by lia;ring. }
 clear E;do 6 (eapply BlockAccess.pop_reads;[discriminate|eassumption|lia|apply Slots;lia|intros ? ?]).
 apply BlockAccess.without_reads;repeat constructor.
Qed.

Definition permissions pol bias e:=G.Permissions
 (Permissions.within (bias+ScoreSetup.callee pol) (Z.of_nat(length(ScoreSetup.code pol))))
 (Permissions.within (ScoreFrame.top e-48) 48).

Lemma operands pol bias e : placement e -> BlockAccess.operands (permissions pol bias e) (store_policy e)
 (bias+ScoreSetup.callee pol) (ScoreSetup.code pol) (ScoreTail.start pol) 8
 (fun s=>reg s RBP=ScoreFrame.top e-8).
Proof.
 intro P;set(top:=ScoreFrame.top e).
 assert (Fit:48<=top<2^64) by (destruct (stack_ok _ P) as [[Lo Hi] _];unfold top,ScoreFrame.top,Rows.frame,sp in *;lia).
 exists (restore++[(5%nat,JMP false (Zip215.ScatterBytes.address-(ScoreSetup.callee pol+ScoreTail.start pol+19)))]).
 split;[destruct pol;vm_compute;reflexivity|split;[reflexivity|]].
 intros c BP;eapply restore_reads;[exact BP|exact Fit|].
 intros a Lo Hi;apply Permissions.span_within;unfold top in *;cbn [Z.of_nat];lia.
Qed.

Lemma returned {w:BatchWindow.t} pol bias parent e caller p q mask ks c :
 LoadedImage.environment pol bias e -> CursorProgram.at_cursor e (writable e) p ks c ->
 ip p=bias+ScoreSetup.callee pol+ScoreTail.start pol -> ScoreSaved.frame bias parent e caller (machine p) ->
 ScoreTail.execute pol bias p=Some q -> ScoreTail.entry bias parent e p q mask ->
 exists t,G.run (permissions pol bias e) (store_policy e) 8 c=Some t /\ CursorProgram.at_cursor e (writable e) q ks t.
Proof.
 intros Site Cur PC F Run Post.
 destruct (LinkedCore.segment _ _ _ Site _ _ _ _ _ _ _ (ScoreSetup.image pol) Cur
    (ScoreTail.writes _ _ _ _ _ _ Post) Run) as (t & Steps & End).
 exists t;split;[|exact End].
 eapply (LinkedCore.checked_block _ _ _ Site);[apply ScoreSetup.image| |apply operands,(LoadedImage.site_placement Site)|exact Cur|exact PC| |exact Steps].
 - intros j J;apply Permissions.within_spec;lia.
 - change (reg c RBP=ScoreFrame.top e-8);rewrite (Related.rd_reg _ _ _ _ (proj1(proj2 Cur)) (proj2(proj2(proj2 Cur)))).
   exact (ScoreSaved.fp _ _ _ _ _ F).
Qed.
