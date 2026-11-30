(* Lift a linked straight-line caller through its own instructions and real
   callee returns. Each CALL consumes the CPU on which it pushed its return
   address. The final RET reads that same byte memory. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.ScalarRefinement sym.cursors.StoreInstructions core.theory.WriteTrace sym.cursors.ScalarWords.
From Machine Require sym.cursors.ScalarBytes.
From Machine.core Require Import Bits Instr State Step.
From Machine.core.theory Require Import Basics Images BlockWalk BlockAccess.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.cursors.ScalarSim.
From Machine Require sym.cursors.StepSim.
Import ListNotations. Local Open Scope Z_scope.
Module B:=ScalarBytes.

Definition scalar pc op:=match op with
 | Save r=>B.SaveG r | Restore r=>B.RestoreG r | Copy d r=>B.CopyG d r
 | Immediate d n=>B.Imm32 d n | LeaSIB d b n=>B.LeaG d (B.Address b None n)
 | Invoke a=>B.CallRelative(a-(pc+5)) | Return=>B.Ret end.
Definition size pc op:=length(encoding pc op).

Lemma agrees slide pc op s carry : encodable pc op=true ->
 let '(dst,out):=caller_step slide pc op s in
 exists loc,B.step slide pc (size pc op) (scalar pc op) s carry =
  Some(B.State loc out carry,caller_stores slide pc op s) /\ w64 dst=w64(at_loc slide loc).
Proof.
 intros E;destruct op as [r|r|d r|d n|d b n|a|];unfold caller_step;
   cbn [scalar];try (eexists;split;[reflexivity|apply w64_idem]).
 - exists (B.Running (next_pc pc (Immediate d n)));split;[|apply w64_idem].
   cbn [B.step];unfold write_register,register_write,set.
   rewrite w64_small by (pose proof (Z.mod_pos_bound n (2^32) ltac:(lia));lia);reflexivity.
 - exists (B.Running (next_pc pc (LeaSIB d b n)));split;[|apply w64_idem].
   cbn [encodable] in E;apply andb_true_iff in E as [_ Fit].
   cbn [B.step B.effective];unfold write_register,register_write,set.
   rewrite (signed32_id _ Fit),Z.add_0_r;reflexivity.
 - set (disp:=a-(pc+5)).
   assert (D:displacement32 (tl(encoding pc (Invoke a)))=disp).
   { change (displacement32 (le_bytes 4 disp++[])=disp);rewrite app_nil_r;apply displacement32_le_bytes,E. }
   cbn [B.step scalar caller_stores];eexists;split;[reflexivity|].
   unfold stack_step;cbn [push_words target_ip at_loc].
   change (w64(w64(slide+(next_pc pc (Invoke a)+displacement32 (tl(encoding pc (Invoke a)))))) =
     w64(slide+(w64(slide+(next_pc pc (Invoke a)+disp))-slide))).
   rewrite D;f_equal;ring.
 - eexists;split;reflexivity.
Qed.

(* Every physical operand is classified using the core's read semantics. *)
Definition stack_reads op (sp:Z):list(Z*nat):=match op with
 | Restore _ | Return=>[(sp,8%nat)] | _=>[] end.
Definition decoded images pc op := encodable pc op=true /\ exists i,
 Images.fetch images pc=Some(size pc op,i) /\ B.lower i=Some(scalar pc op) /\
 forall c next,G.operand_reads c i next=stack_reads op (reg c RSP).
Fixpoint certified images pc code := match code with
 | []=>True | op::tl=>decoded images pc op /\ certified images (next_pc pc op) tl end.

(* Check the caller's own stack reads once from its entry RSP. Each child
   restores the stack to the value immediately before its CALL. *)
Fixpoint stack_plan (read:Z->bool) (pol:State.policy) sp code : Prop :=match code with
 | []=>True
 | op::tail=>match op with
   | Save _=>permitted pol (w64(sp-8)) 8=true /\ stack_plan read pol (w64(sp-8)) tail
   | Restore d=>d<>4%nat /\ G.span_ok read sp 8=true /\ stack_plan read pol (w64(sp+8)) tail
   | Copy d _ | Immediate d _ | LeaSIB d _ _=>d<>4%nat /\ stack_plan read pol sp tail
   | Invoke _=>permitted pol (w64(sp-8)) 8=true /\ stack_plan read pol sp tail
   | Return=>G.span_ok read sp 8=true end end.

Lemma planned_read read pol op sp tail : stack_plan read pol sp (op::tail) ->
 forall a n,In (a,n) (stack_reads op sp) -> G.span_ok read a n=true.
Proof.
 destruct op;cbn [stack_reads stack_plan];intros Plan a n In;try contradiction;
 destruct In as [E|[]];injection E as <- <-;tauto.
Qed.
Lemma planned_next read pol slide pc op tail s dst mid : well_formed s ->
 stack_plan read pol (regs s 4%nat) (op::tail) -> caller_step slide pc op s=(dst,mid) ->
 match op with Return=>True | Invoke _=>stack_plan read pol (w64(regs mid 4%nat+8)) tail
 | _=>stack_plan read pol (regs mid 4%nat) tail end.
Proof.
 intros W;destruct op;cbn [stack_plan caller_step];intros Plan E;injection E as <- <-;
  cbn [apply_stack push_words stack_step result_regs regs with_words write_register set_regs register_write advance_rsp put Nat.eqb];
  try exact I;try exact Plan; try exact (proj2 Plan).
 all: try (destruct Plan as [Dst Plan];unfold register_write,put;rewrite (proj2(Nat.eqb_neq _ _) Dst);tauto).
 destruct Plan as [_ Plan].
 change (stack_plan read pol (w64(w64(regs s 4%nat-8)+8)) tail).
 unfold w64;rewrite Z.add_mod_idemp_l by lia;replace (regs s 4%nat-8+8) with (regs s 4%nat) by ring.
 rewrite Z.mod_small by apply W;exact Plan.
Qed.

Section Caller.
Variables (slide:Z) (images:list image) (pol:State.policy) (bank:nat->nat->bool).
Variable perm:G.permissions.
Hypothesis Text:BlockAccess.executable (G.executable perm) slide images.
Definition tied ip s carry c:=State.rip c=w64 ip /\ related s carry bank c.

Lemma one pc op tail s carry c : stack_plan (G.readable perm) pol (regs s 4%nat) (op::tail) -> decoded images pc op -> images_ok slide images c ->
 well_formed s -> tied (slide+pc) s carry c ->
 confined (fun x=>State.writable pol x=true) (caller_stores slide pc op s) ->
 let '(ip,mid):=caller_step slide pc op s in exists u,G.step perm pol c=Some u /\
   tied ip mid carry u /\ well_formed mid.
Proof.
 intros Plan [Valid [i [Code [Lower Reads]]]] Im W [PC R] Safe.
 pose proof (agrees slide pc op s carry Valid) as Agreement.
 destruct (caller_step slide pc op s) as [ip mid];destruct Agreement as [loc [Exec At]].
 destruct (StepSim.lower_sim _ _ (Images.fetch_valid _ _ _ _ Code) Lower slide pc (size pc op) s carry bank c _ _ pol W R Exec Safe)
   as [u [Tick [End P]]].
 exists u;split.
 - rewrite (BlockAccess.fetched perm pol slide images pc _ _ c Im Text PC Code),<-Z.add_assoc;[exact Tick|].
   intros a n;rewrite Reads,(rd_reg _ _ _ _ W R RSP);apply (planned_read _ pol _ _ tail Plan).
 - split;[exact (conj (eq_trans P (eq_sym At)) End)|exact (ScalarWords.step_wf _ _ _ _ _ _ _ _ W Exec)].
Qed.
Variable child:Z->cpu->Z->cpu->Prop.
Hypothesis Out:Images.readonly slide images pol.
Hypothesis invoke:forall ip s ret out carry c,
 child ip s ret out -> images_ok slide images c -> tied ip s carry c ->
 exists n t,G.run perm pol n c=Some t /\ tied ret out None t /\ well_formed out /\ regs out 4%nat=w64(regs s 4%nat+8).

(* The stack plan checks the caller's own reads and pushes. A child
   supplies a guarded execution from the actual state reached by CALL. *)
Theorem calls_run code : forall pc s carry c ret out,
 stack_plan (G.readable perm) pol (regs s 4%nat) code ->
 certified images pc code -> runs child slide pc code s ret out -> images_ok slide images c ->
 well_formed s -> tied (slide+pc) s carry c ->
 exists n t,G.run perm pol n c=Some t /\ tied ret out None t.
Proof.
 induction code as [|op tl IH];intros pc s carry c ret out Plan Cert Trace Im W At.
 - contradiction.
 - destruct Cert as [Cert More].
   assert (Safe:confined (fun x=>State.writable pol x=true) (caller_stores slide pc op s)).
   { destruct op;try constructor;try constructor;intros x X;
       apply (Policy.permitted_in _ _ _ x (proj1 Plan));exact X. }
   pose proof (one pc op tl s carry c Plan Cert Im W At Safe) as One.
   cbn [runs] in Trace;remember (caller_step slide pc op s) as next eqn:Eq;destruct next as [dst mid].
   pose proof (planned_next _ pol _ _ _ _ _ _ _ W Plan (eq_sym Eq)) as NextPlan.
   destruct One as (u & Tick & Input & WF).
   assert (After:images_ok slide images u).
   { eapply (images_after _ _ _ 1 c u);[exact Out|exact Im|apply (Access.run_erases perm);cbn [G.run];now rewrite Tick]. }
   assert (Fall:match op with Invoke _|Return=>True|_=>dst=w64(slide+next_pc pc op) end)
     by (destruct op;try exact Logic.I;apply (f_equal (@fst _ _)) in Eq;exact Eq).
   assert (Straight:dst=w64(slide+next_pc pc op) ->
     stack_plan (G.readable perm) pol (regs mid 4%nat) tl ->
     runs child slide (next_pc pc op) tl mid ret out ->
     exists n t,G.run perm pol n c=Some t /\ tied ret out None t).
   { intros Addr Planned Rest;destruct Input as [IP Match];rewrite Addr,w64_idem in IP.
     destruct (IH _ _ carry u _ _ Planned More Rest After WF (conj IP Match)) as (n & t & Run & End).
     exists (S n),t;split;[cbn [G.run];now rewrite Tick|exact End]. }
   destruct op;try solve [exact (Straight Fall NextPlan Trace)].
   + destruct Trace as (back & Call & Rest).
     destruct (invoke _ _ _ _ carry u Call After Input) as (n & v & Run & [IP Match] & Words & Stack).
     rewrite w64_idem in IP.
     destruct (IH _ _ None v _ _ ltac:(now rewrite Stack) More Rest
       (images_after _ _ _ _ _ _ Out After (Access.run_erases _ _ _ _ _ Run)) Words (conj IP Match)) as (k & t & Steps & End).
     exists (S(n+k)),t;split;[cbn [G.run];rewrite Tick;eapply Access.run_append;eassumption|exact End].
   + destruct Trace as [-> ->];exists 1%nat,u;split;[cbn [G.run];now rewrite Tick|].
     destruct Input as [IP Match];split;[exact IP|destruct Match;constructor;assumption || exact Logic.I].
Qed.
End Caller.
