(* Reads of the descriptor transpose and its preparation arguments. RBX
   addresses the eight selected rows and RSP addresses the saved table pointer. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import State Instr.
From Machine.core Require Step Access.
From Machine.core.theory Require Permissions Basics BlockAccess BlockWalk Policy.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.VerifyBatch Require Import Image.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition permissions o (text:list Z) areas := G.Permissions
 (Permissions.within o (Z.of_nat(length text))) (RegionAccess.in_regions areas).

(* The descriptor rows of the window, the saved table pointer and, for a
   short window, the padded copy in the frame. *)
Definition ranges base n f := [(base,40*Z.of_nat(Nat.min n 8));(f+936,8);
 (f,if (n<?8)%nat then 320 else 0)].

Definition body := Eval vm_compute in
 match BlockWalk.decode_block 41 [(0,Image.local_code)] 82 with Some ops=>ops | None=>[] end.
Definition block delta := body++[(5%nat,CALL (delta-offset Prepared))].
Definition bound text delta := BlockWalk.decode_block 42 [(0,text)] 82=Some(block delta).

Lemma transpose text delta o writes areas row frame : bound text delta ->
 In (row,320) areas -> In (frame+936,8) areas ->
 fits64 row 320 -> fits64 frame 960 ->
 BlockAccess.operands (permissions o text areas) writes o text 82 42
   (fun s=>reg s RBX=row /\ reg s RSP=frame).
Proof.
 intros Bytes Rows Slot [A B] [C D]. exists (block delta);split;[exact Bytes|split;[reflexivity|]].
 intros s Ptrs. set (pre:=fun s=>reg s RBX=row /\ reg s RSP=frame) in *.
 set (stack:=fun s=>reg s RSP=frame).
 change (pre s) in Ptrs.
 Local Ltac read_span areas row frame Regs :=
   first [solve [intros ? ? []]|
     unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;
     unfold Step.ea;cbn [tuple Step.disp_value];
     rewrite Regs;rewrite Basics.w64_small by lia;
     first [eapply (RegionAccess.span_region areas row 320);[assumption|lia|lia|lia|lia]|
            eapply (RegionAccess.span_region areas (frame+936) 8);[assumption|lia|lia|lia|lia]]].
 Local Ltac kept E :=
   cbn [Step.exec Step.writes_result] in E;
   try (unfold State.store in E;destruct (State.permitted _ _ _);[|discriminate]);
   injection E as <-.
 Local Ltac next_row areas row frame pre s Ptrs :=
   eapply BlockAccess.follow with (pre:=pre) (post:=pre);
   [exact Ptrs|intros c [BX SP];read_span areas row frame BX|
    intros c u [BX SP] E;kept E;exact (conj BX SP)|
    clear s Ptrs;intros s Ptrs].
 do 36 (next_row areas row frame pre s Ptrs).
 eapply BlockAccess.follow with (pre:=pre) (post:=stack);
   [exact Ptrs|intros c [_ SP];intros ? ? []|
    intros c u [_ SP] E;kept E;exact SP|clear s Ptrs;intros s SP].
 do 4 (eapply BlockAccess.follow with (pre:=stack) (post:=stack);
   [exact SP|intros c Top;unfold stack in Top;read_span areas row frame Top|
    intros c u Top E;kept E;exact Top|clear s SP;intros s SP]).
 intros. apply BlockAccess.without_reads;repeat constructor.
Qed.
