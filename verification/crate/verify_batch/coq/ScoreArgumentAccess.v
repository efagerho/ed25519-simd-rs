(* The parent reads two qwords and one byte to construct the scorer's
   arguments. Check the addresses before the same slots are overwritten. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State Instr.
From Machine.core Require Step Access.
From Machine.core.theory Require Permissions Basics BlockAccess Reads Policy Program.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.VerifyBatch Require Import Return.
From Ed25519Simd.VerifyBatch Require ScoreSetup.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition ranges f:=[(f+832,8);(f+840,1);(f+944,8)].
Definition permissions origin (text:list Z) f:=G.Permissions
 (Permissions.within origin (Z.of_nat(length text))) (RegionAccess.in_regions (ranges f)).

Local Ltac read_slot f ptr off slot :=
 unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;
 unfold Step.ea;cbn [Instr.tuple Step.disp_value];rewrite ptr,Basics.w64_small by lia;
 match goal with |- G.span_ok _ ?addr _=true=>replace addr with (f+off) by ring end;
 apply slot;[cbn [ranges In];tauto|lia|lia].

Lemma reads pol pc origin (text:list Z) e : ScoreSetup.bound pol pc text -> placement e ->
 BlockAccess.operands (permissions origin text (Rows.frame e)) (store_policy e)
    origin text 458 15 (fun c=>reg c RSP=Rows.frame e).
Proof.
 intros [_ [_ Decode]] Place;exists (ScoreSetup.block pol pc);split;[exact Decode|split;[reflexivity|]].
 intros s SP;set(f:=Rows.frame e) in *;pose proof(proj1(stack_ok _ Place)) as [Lo Hi].
 assert (Fit:0<=f /\ f+960<2^64) by (unfold f,Rows.frame,sp in *;lia).
 set (read:=RegionAccess.in_regions (ranges f)).
 assert (Slot:forall a n,In (f+a,Z.of_nat n) (ranges f) -> 0<=a -> a+Z.of_nat n<=960 ->
   G.span_ok read (f+a) n=true) by
   (intros a n Here A B;eapply RegionAccess.span_region;[exact Here| | | |];lia).
 change (BlockAccess.reads read (store_policy e) origin 458 (ScoreSetup.block pol pc) s).
 split;[intros ? ? []|intros a Lea].
 apply Policy.some_inj in Lea;subst a.
 set (a:=with_pc _ _) in *.
 assert (DI:reg a RDI=f+768).
 { unfold a;rewrite Reads.reg_with_pc,Reads.reg_set_reg_same.
   unfold Step.ea;cbn [Instr.tuple Step.disp_value];rewrite SP,Basics.w64_idem,Basics.w64_small by lia;ring. }
 assert (Top:reg a RSP=f) by exact SP.
 clearbody a;clear SP.
 split.
 { read_slot f DI 832 Slot. }
 intros b Load;apply Policy.some_inj in Load;subst b;set(b:=with_pc _ _) in *.
 assert (Ptrs:reg b RSP=f /\ reg b RDI=f+768) by exact (conj Top DI).
 clearbody b;clear a Top DI.
 split;[intros ? ? []|intros c Store].
 cbn [Step.exec] in Store;unfold State.store in Store.
 destruct (State.permitted _ _ _) eqn:OK;[|discriminate];injection Store as <-.
 set(c:=with_pc _ _) in *.
 assert (Saved:reg c RSP=f /\ reg c RDI=f+768) by exact Ptrs.
 clearbody c;clear b Ptrs OK.
 split.
 { read_slot f (proj2 Saved) 840 Slot. }
 intros d Load;apply Policy.some_inj in Load;subst d;set(d:=with_pc _ _) in *.
 assert (Top:reg d RSP=f) by exact (proj1 Saved).
 clearbody d;clear c Saved.
 split.
 { read_slot f Top 944 Slot. }
 intros;apply BlockAccess.without_reads;repeat constructor.
Qed.

Lemma run pol bias pc text e s t : ScoreSetup.bound pol pc text -> placement e ->
 MemoryGeometry.fits64 (bias+pc) (Z.of_nat(length text)) ->
 (forall x,bias+pc<=x<bias+pc+Z.of_nat(length text) -> ~writable e x) ->
 Machine.core.theory.Program.loaded s (bias+pc) text -> State.rip s=Bits.w64(bias+pc+458) -> reg s RSP=Rows.frame e ->
 Step.run (store_policy e) 15 s=Some t ->
 G.run (permissions (bias+pc) text (Rows.frame e)) (store_policy e) 15 s=Some t.
Proof.
 intros Code Place Fit RO Map PC SP Steps;eapply BlockAccess.run_symbol;[exact Map|exact Fit| | |exact (reads pol pc _ _ _ Code Place)|exact PC|exact SP|exact Steps].
 - intros j J;apply Bool.not_true_is_false;intro W;apply (RO (bias+pc+Z.of_nat j) ltac:(lia)),store_policy_spec,W.
 - intros j J;apply Permissions.within_spec;lia.
Qed.
