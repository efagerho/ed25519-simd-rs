(* Run the complete ladder-step wrapper from its linked bytes. Its five
   callees consume and return the physical CPU reached by the wrapper. *)
From Coq Require Import List ZArith Lia Bool.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch
 core.theory.WriteTrace sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Import Images.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.regions.RegionABI sym.cursors.CallerRun.
From Ed25519Simd.LadderStep Require Import Callees LinkedBytes Audit Calls LeafHistory.
From Ed25519Simd.LadderStep Require PointTraceCore.
Import ListNotations. Local Open Scope Z_scope.

Local Notation symbols:=Audit.texts.
Lemma instructions : CallerRun.certified symbols wrapper_pc program.
Proof.
 cbv [program prologue epilogue affine_setup defer_double app CallerRun.certified CallerRun.decoded].
 repeat first [split|eexists];vm_compute;reflexivity.
Qed.

Definition permits sc pad pt x : State.writable (Audit.store_policy sc pad pt) x=true <-> writable sc pad pt x.
Proof. unfold Audit.store_policy,RegionABI.buffers_policy,writable;cbn [State.writable];now rewrite orb_true_iff,!RegionABI.between_spec. Qed.

Section Run.
Variables (slide sc pad pt cache:Z).
Hypothesis Place:placement_ok slide sc pad pt cache.
Let pol:=Audit.store_policy sc pad pt.

Lemma placed : forall a raw,In(a,raw) symbols -> fits64 (slide+a) (Z.of_nat(length raw)) /\
 forall x,slide+a<=x<slide+a+Z.of_nat(length raw) -> ~writable sc pad pt x.
Proof.
 intros a raw Member;assert (InText:In(a,Z.of_nat(length raw)) [(wrapper_pc,wrapper_size);(double4_pc,dsize);(cached_pc,asize)])
  by (destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;repeat first [left;reflexivity|right]).
 destruct (code_regions _ _ _ _ _ Place _ _ InText) as [Fit [Pt [_ Stack]]].
 split;[exact Fit|];unfold writable,disjoint in *;intros;lia.
Qed.

Lemma immutable : readonly slide symbols pol.
Proof.
 intros a raw I j J;destruct (State.writable pol _) eqn:W;[|reflexivity].
 exfalso;apply (proj2(placed _ _ I) (slide+a+Z.of_nat j) ltac:(lia)).
 exact (proj1(permits _ _ _ _) W).
Qed.

Lemma caller_stack : CallerRun.stack_plan (RegionAccess.G.readable (Audit.permissions slide sc pad pt cache))
 pol wrapper_pc (sc+1320+pad) program.
Proof.
 pose proof (stack_fits _ _ _ _ _ Place) as [Lo Hi];pose proof (padding_bounds _ _ _ _ _ Place) as Pad.
 assert (Slot:forall sp,sc-16<=sp -> sp+8<=sc+1328+pad ->
    RegionAccess.G.span_ok (RegionAccess.G.readable (Audit.permissions slide sc pad pt cache)) sp 8=true).
 { intros sp L H;eapply RegionAccess.span_region with (base:=sc-16) (size:=1344+pad);
    [now right;right;left|lia|lia|lia|change (sp+8<=sc-16+(1344+pad));lia]. }
 assert (Push:forall sp,sc-16<=sp -> sp+8<=sc+1320+pad -> State.permitted pol sp 8=true).
 { intros sp L H;unfold State.permitted;apply forallb_forall;intros j J;apply in_seq in J.
   apply permits;right;lia. }
 cbn [program prologue epilogue app affine_setup defer_double CallerRun.stack_plan].
 repeat split;try discriminate;first [apply Slot|apply Push];
 repeat match goal with |- context[Bits.w64 ?x] => rewrite (Basics.w64_small x) by lia end;lia.
Qed.

Lemma run p ret out c bank : runs (checked_call slide sc pad pt cache) slide wrapper_pc program (machine p) ret out ->
 images slide (mem(machine p)) -> well_formed(machine p) ->
 regs (machine p) 4%nat=sc+1320+pad -> related (machine p) (carry p) bank c -> State.rip c=Bits.w64(slide+wrapper_pc) ->
 exists n t,RegionAccess.G.run (Audit.permissions slide sc pad pt cache) pol n c=Some t /\ State.rip t=Bits.w64 ret /\ related out None bank t.
Proof.
 intros Trace [Code [Double Add]] W SP0 R PC;rewrite double_binding in Double;rewrite add_binding in Add.
 eapply (CallerRun.calls_run slide symbols pol bank (Audit.permissions slide sc pad pt cache) (BlockAccess.mapped_executable _ _) (checked_call slide sc pad pt cache) immutable);
   [|now rewrite SP0;apply caller_stack|exact instructions|exact Trace| |exact W|exact (conj PC R)].
 - intros ip s back after carry v Call Im [IP Match].
   destruct (proj2 Call) as [WF [SP [_ [Pt _]]]].
   assert (Map:forall a raw,In(a,raw) symbols -> mapped (mem s) (slide+a) raw).
   { intros a raw I j J;rewrite <-(rd_mem _ _ _ _ WF Match);apply (proj1(Im _ _ I)),J. }
   assert (Maps:images slide (mem s)).
   { split;[apply (Map _ _ (or_introl eq_refl))|split;[rewrite double_binding;apply (Map _ _ (or_intror(or_introl eq_refl)))|rewrite add_binding;apply (Map _ _ (or_intror(or_intror(or_introl eq_refl)))) ]]. }
   destruct (LeafHistory.invoke _ _ _ _ _ _ _ _ _ (proj1(padding_bounds _ _ _ _ _ Place)) Call Maps) as [Words Stack].
   destruct (PointTraceCore.invoke _ _ _ _ _ _ _ _ _ _ _ _ pol Call Match IP
     (Map _ _ (or_intror(or_introl eq_refl))) (Map _ _ (or_intror(or_intror(or_introl eq_refl)))))
     as (n & t & Run & End).
   + intros x H;apply permits;unfold callee_writable in H;rewrite Pt,SP in H;unfold writable;lia.
   + exists n,t;split;[exact Run|split;[exact End|split;[exact Words|]]].
     rewrite <-Stack;apply eq_sym,Basics.w64_small,Words.
 - intros a raw I;split;[|exact (proj1(placed _ _ I))].
   intros j J;rewrite (rd_mem _ _ _ _ W R);destruct I as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;auto.
Qed.
End Run.
