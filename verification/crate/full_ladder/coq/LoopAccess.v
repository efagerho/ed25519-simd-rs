(* Lift scalar glue from a live cursor to a guarded run. The decoder checks
   the assembly bytes; each block supplies only its data operand bounds. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.cursors.StoreHistory
 sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Machine.core Require Bits State Instr Step.
From Machine.core.theory Require Permissions Policy BlockAccess BlockWalk Images Reads Basics.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.regions.RegionAccess sym.regions.RegionABI sym.cursors.FetchSim.
From Ed25519Simd.FullLadder Require Import LinkedBytes Program Operands Audit LoopFrame.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.
Definition writes s := RegionABI.buffers_policy (regs s 7%nat) (regs s 7%nat+1280) (top s-5032) (top s-64).
Local Notation raw := [(0,symbol_bytes)].

Section Framing.
Variables (slide:Z) (s:cpu).
Hypothesis P:placement slide s.
Local Notation origin := (slide+entry_pc).
Local Notation perm := (permissions slide s).
Lemma immutable : Images.readonly origin raw (writes s).
Proof.
 destruct (loaded_images _ _ P _ _ (or_introl eq_refl)) as [_ [Pt St]].
 apply RegionABI.buffers_readonly;unfold disjoint,top in *;lia.
Qed.
Lemma executable : BlockAccess.executable (G.executable perm) origin raw.
Proof.
 intros a bs [Eq|[]] j J;injection Eq as <- <-;rewrite Z.add_0_r.
 eapply BlockAccess.image_member;[left;reflexivity|lia].
Qed.
Lemma stack_span c width : top s-5032<=c -> c+Z.of_nat width<=top s+8 ->
 G.span_ok (G.readable perm) c width=true.
Proof.
 intros Lo Hi;pose proof(frame_range _ _ P) as Fit.
 eapply RegionAccess.span_region;[left;reflexivity| | | |];unfold fits64,top in *;lia.
Qed.

Definition guards off n (pre:State.state->Prop) := forall c t,
 Images.images_ok origin raw c -> State.rip c=Bits.w64(origin+off) -> pre c ->
 Step.run (writes s) n c=Some t -> G.run perm (writes s) n c=Some t.

Lemma block off n ops (pre:State.state->Prop) :
 BlockWalk.decode_block n raw off=Some ops -> length ops=n ->
 (forall c,pre c -> BlockAccess.reads (G.readable perm) (writes s) origin off ops c) ->
 guards off n pre.
Proof.
 intros Dec <- Read c t Im PC H Run.
 eapply BlockAccess.run_checked;[exact immutable|apply executable|exact Im|exact PC|exact Dec|apply Read,H|exact Run].
Qed.

Lemma segment off n (pre:State.state->Prop) p q : guards off n pre -> ip p=origin+off ->
 (forall ks c,related (machine p) (carry p) ks c -> pre c) ->
 mapped (mem(machine p)) origin symbol_bytes -> well_formed(machine p) ->
 LinkedRun.segment origin symbol_bytes n p=Some q -> StoreHistory.extends (writable s) p q -> native slide s p q.
Proof.
 intros Guard At Pre Map WF Seg [ws [Log [Safe _]]] pol Loan ks c PC Rel.
 assert (Allowed:forall x,writable s x -> State.writable (writes s) x=true) by
   (intros x Own;apply RegionABI.buffers_allow,Own).
 pose proof (proj1(loaded_images _ _ P _ _ (or_introl eq_refl))) as Fit.
 destruct (FetchSim.segment_sim _ _ Allowed _ _ _ _ _ ks c Fit (outside_image _ _ _ _ P (or_introl eq_refl))
   Seg ltac:(intros xs E;rewrite Log in E;apply app_inv_head in E;now subst xs) Map WF Rel PC) as (t & Run & End & IP).
 assert (Im:Images.images_ok origin raw c).
 { intros a bs [Eq|[]];injection Eq as <- <-;rewrite Z.add_0_r;split;[|exact Fit].
   exact (rd_image WF Rel Map). }
 exists n,t;split;[|auto].
 eapply Permissions.run_weaken with (small:=perm) (inner:=writes s);[|intros;assumption|intros;assumption|apply (Guard _ _ Im (eq_trans PC (f_equal Bits.w64 At)) (Pre _ _ Rel) Run)].
 intros x Own;apply Loan;unfold writes,RegionABI.buffers_policy in Own;cbn [State.writable] in Own;
 now rewrite Bool.orb_true_iff,!RegionABI.between_spec in Own.
Qed.
End Framing.

Ltac linked_block budget offset :=
 let raw:=constr:([(0,symbol_bytes)]) in
 let d:=eval vm_compute in (BlockWalk.decode_block budget raw offset) in
 lazymatch d with Some ?lines=>eapply block with (ops:=lines);[assumption|vm_compute;reflexivity|reflexivity|]
 end.

Lemma start slide s : placement slide s -> guards slide s 822 1 (fun _=>True).
Proof. intro P;linked_block 1%nat 822;intros;apply BlockAccess.without_reads;repeat constructor. Qed.

Lemma back slide s : placement slide s -> guards slide s 875 2 (fun _=>True).
Proof. intro P;linked_block 2%nat 875;intros;apply BlockAccess.without_reads;repeat constructor. Qed.

Definition base_pointer s c:=State.reg c State.RBP=top s-8.

(* Reduce only the decoded instructions and the register projections used by
   their operands. MOVs that set argument registers preserve the frame base. *)
Local Ltac register_values :=
 repeat first [rewrite Reads.reg_with_pc | rewrite Reads.reg_set_flags |
   rewrite Reads.reg_set_reg_same | rewrite Reads.reg_set_reg_other by discriminate |
   rewrite Basics.w64_idem].
Local Ltac stack_operand P BP :=
 unfold Permissions.data_allowed;cbn [G.operand_reads];
 first [solve [intros a n []] |
   apply Permissions.single_span;unfold Step.ea;cbn [Instr.tuple Step.disp_value];
   register_values;rewrite BP;
   repeat match goal with |- context [Bits.w64 ?v] => rewrite (Basics.w64_small v ltac:(lia)) end;
   apply (stack_span _ _ P);cbn [Z.of_nat];lia].
Local Ltac stack_block P BP :=
 try unfold BlockAccess.reads;repeat lazymatch goal with
 | |- BlockAccess.checks _ _ _ _ [] _ _ => exact I
 | |- BlockAccess.checks _ _ _ _ (_::_) _ _ =>
   split;[stack_operand P BP|intros ? E;
      first [apply Policy.some_inj in E;subst | idtac]]
 end.

Lemma stage slide s : placement slide s -> guards slide s 828 7 (base_pointer s).
Proof.
 intro P;linked_block 7%nat 828;intros c BP;unfold base_pointer in BP.
 pose proof (frame_range _ _ P) as Fit;change (fits64 (top s-5032) 5041) in Fit;unfold fits64 in Fit.
 stack_block P BP.
Qed.

Lemma restore slide s : placement slide s -> guards slide s 880 8 (base_pointer s).
Proof.
 intro P;linked_block 8%nat 880;intros c BP;unfold base_pointer in BP.
 pose proof (frame_range _ _ P) as Fit;change (fits64 (top s-5032) 5041) in Fit;unfold fits64 in Fit.
 split;[intros a n []|intros u E].
 assert (Stack:State.reg u State.RSP=top s-48).
 { apply Policy.some_inj in E;subst u;rewrite Reads.reg_with_pc,Reads.reg_set_reg_same.
   unfold Step.ea;cbn [Instr.tuple Step.disp_value];rewrite Basics.w64_idem,BP,Basics.w64_small by lia;ring. }
 clear E. do 6 (eapply BlockAccess.pop_reads;[discriminate|eassumption|lia|apply (stack_span _ _ P);cbn [Z.of_nat];lia|intros ? ?]).
 split;[unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;match goal with H:State.reg ?c State.RSP=_ |- context[State.reg ?c State.RSP] =>rewrite H end;
    apply (stack_span _ _ P);cbn [Z.of_nat];lia|intros;exact I].
Qed.

Lemma step_tail slide s (last:bool) : placement slide s ->
 guards slide s (if last then 867 else 870) (if last then 2 else 1) (base_pointer s).
Proof.
 intro P;destruct last.
 - linked_block 2%nat 867;intros c BP;unfold base_pointer in BP.
   pose proof (frame_range _ _ P) as Fit;change (fits64 (top s-5032) 5041) in Fit;unfold fits64 in Fit.
   stack_block P BP.
 - linked_block 1%nat 870;intros;apply BlockAccess.without_reads;repeat constructor.
Qed.

(* The condition at 865 reads the flag set by CMP R15D,1. Retain its
   successor and RBP so the mode load is checked only on the last round. *)
Lemma step_branch slide s c t count : placement slide s ->
 Images.images_ok (slide+entry_pc) raw c -> State.rip c=Bits.w64(slide+entry_pc+853) ->
 base_pointer s c -> State.reg c State.R15=count -> 1<=count<=31 ->
 Step.run (writes s) 5 c=Some t ->
 G.run (permissions slide s) (writes s) 5 c=Some t /\
 State.rip t=Bits.w64(slide+entry_pc+(if count=?1 then 867 else 870)) /\ base_pointer s t.
Proof.
 intros P Im PC BP Count Bound Run.
 let d:=eval vm_compute in (BlockWalk.decode_block 5 raw 853) in
 lazymatch d with Some ?ops=>assert (Dec:BlockWalk.decode_block 5 raw 853=Some ops) by (vm_compute;reflexivity) end.
 split.
 - match type of Dec with _=Some ?ops=>change (G.run (permissions slide s) (writes s) (length ops) c=Some t) end.
   eapply BlockAccess.run_checked;[apply immutable,P|apply executable|exact Im|exact PC|exact Dec|
     apply BlockAccess.without_reads;repeat constructor|exact Run].
 - pose proof (BlockWalk.execute_complete _ _ _ _ (immutable _ _ P) _ _ _ _ Im PC Dec Run) as Exec.
   cbn [BlockWalk.execute Step.exec Step.holds Step.alu_result Step.writes_result option_map
     Instr.width_bits] in Exec.
   repeat match type of Exec with context [if ?test then _ else None] => destruct test eqn:? in Exec;[|discriminate] end.
   injection Exec as <-;split.
   + rewrite Reads.rip_with_pc. f_equal.
     repeat first [rewrite Reads.zf_with_pc | rewrite Reads.zf_set_flags | rewrite Reads.reg_with_pc |
       rewrite Reads.reg_set_flags | rewrite Reads.reg_set_reg_other by discriminate].
     rewrite Count. change (1 mod 2^32) with 1.
     rewrite (Z.mod_small count) by lia.
     change ((if negb ((count-1) mod 2^32=?0) then slide+entry_pc+865+2+3 else slide+entry_pc+865+2)
       =slide+entry_pc+(if count=?1 then 867 else 870)).
     rewrite Z.mod_small by lia.
     destruct (count=?1) eqn:E.
     * apply Z.eqb_eq in E;rewrite E;change (slide+entry_pc+865+2=slide+entry_pc+867);ring.
     * apply Z.eqb_neq in E;rewrite (proj2 (Z.eqb_neq (count-1) 0) ltac:(lia));cbn [negb];ring.
   + unfold base_pointer in *;register_values;exact BP.
Qed.

Lemma step_call slide s count : placement slide s -> 1<=count<=31 ->
 guards slide s 853 (5+(if (count=?1)%Z then 2 else 1))%nat
   (fun c=>base_pointer s c /\ State.reg c State.R15=count).
Proof.
 intros P Bound c t Im PC [BP Count] Run.
 destruct (Policy.run_prefix _ _ _ _ _ Run) as (u & First & Tail).
 destruct (step_branch _ _ _ _ _ P Im PC BP Count Bound First) as [Into [At Frame]].
 eapply Permissions.run_append;[exact Into|].
 eapply (step_tail _ _ (count=?1) P);[eapply Images.images_after;[apply immutable,P|exact Im|exact First]|exact At|exact Frame|exact Tail].
Qed.
