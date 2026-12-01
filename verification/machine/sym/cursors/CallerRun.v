(* Lift a linked straight-line caller through its own instructions and real
   callee returns. Each CALL consumes the CPU on which it pushed its return
   address. The final RET reads that same byte memory. *)
From Machine.sym.assembly Require Instructions.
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

Definition size pc (op:command):=length(encoding pc op).

(* Split the instruction of an encodable command into its seven forms. *)
Ltac forms op pc E := revert E;unfold encodable;destruct (op pc) eqn:At;try discriminate;
 repeat match goal with |-context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate end;intro E.

Lemma agrees slide pc op s carry : encodable pc op=true ->
 let '(dst,out):=caller_step slide pc op s in
 exists loc,B.step slide pc (size pc op) (op pc) s carry =
  Some(B.State loc out carry,caller_stores slide pc op s) /\ w64 dst=w64(at_loc slide loc).
Proof.
 intros E;unfold caller_step,caller_stores;forms op pc E;rewrite B.step_interpret;unfold B.interpret;cbn [B.interpret_at];
 try (eexists;split;[reflexivity|apply w64_idem]).
 - exists (B.Running (next_pc pc op));split;[|apply w64_idem].
   rewrite w64_small by (pose proof (Z.mod_pos_bound imm (2^32) ltac:(lia));lia);reflexivity.
 - apply andb_true_iff in E as [_ Fit];exists (B.Running (next_pc pc op));split;[|apply w64_idem].
   cbn [B.scaled_index B.disp_x1 B.effective];rewrite (signed32_id _ Fit),Z.add_0_r;reflexivity.
 - assert (D:destination pc op=next_pc pc op+rel).
   { unfold destination,encoding;rewrite At;f_equal;exact (displacement32_le_bytes _ E). }
   eexists;split;[reflexivity|];cbn [at_loc];rewrite D.
   transitivity (w64(slide+(next_pc pc op+rel)));[apply w64_idem|].
   rewrite <-(w64_idem (slide+(next_pc pc op+rel))) at 1;f_equal;unfold next_pc,size;ring.
 - eexists;split;reflexivity.
Qed.

(* Every physical operand is classified using the core's read semantics. *)
Definition stack_reads i (sp:Z):list(Z*nat):=match i with
 | POP _ | RET=>[(sp,8%nat)] | _=>[] end.
Definition decoded images pc op := encodable pc op=true /\
 Images.fetch images pc=Some(size pc op,op pc).
Fixpoint certified images pc code := match code with
 | []=>True | op::tl=>decoded images pc op /\ certified images (next_pc pc op) tl end.
Lemma command_reads pc op c next : encodable pc op=true ->
 G.operand_reads c (op pc) next=stack_reads (op pc) (reg c RSP).
Proof. intro E;forms op pc E;reflexivity. Qed.

(* Check the caller's own stack reads once from its entry RSP. Each child
   restores the stack to the value immediately before its CALL. *)
Fixpoint stack_plan (read:Z->bool) (pol:State.policy) pc sp code : Prop :=match code with
 | []=>True
 | op::tail=>let next:=next_pc pc op in match op pc with
   | PUSH _=>permitted pol (w64(sp-8)) 8=true /\ stack_plan read pol next (w64(sp-8)) tail
   | POP d=>gn d<>4%nat /\ G.span_ok read sp 8=true /\ stack_plan read pol next (w64(sp+8)) tail
   | CALL _=>permitted pol (w64(sp-8)) 8=true /\ stack_plan read pol next sp tail
   | RET=>G.span_ok read sp 8=true
   | MOVrr _ d _ | MOVri32 d _ | LEA d _=>gn d<>4%nat /\ stack_plan read pol next sp tail
   | _=>True end end.

Lemma planned_read read pol pc op sp tail : stack_plan read pol pc sp (op::tail) ->
 forall a n,In (a,n) (stack_reads (op pc) sp) -> G.span_ok read a n=true.
Proof.
 cbn [stack_plan];destruct (op pc);cbn [stack_reads];intros Plan ? ? In;try contradiction;
 destruct In as [E|[]];injection E as <- <-;tauto.
Qed.
Lemma planned_next read pol slide pc op tail s dst mid : well_formed s -> encodable pc op=true ->
 stack_plan read pol pc (regs s 4%nat) (op::tail) -> caller_step slide pc op s=(dst,mid) ->
 match op pc with RET=>True | CALL _=>stack_plan read pol (next_pc pc op) (w64(regs mid 4%nat+8)) tail
 | _=>stack_plan read pol (next_pc pc op) (regs mid 4%nat) tail end.
Proof.
 intros W E;cbn [stack_plan];unfold caller_step;forms op pc E;intros Plan Eq;injection Eq as <- <-;
  cbn [pop push push_words returning regs with_words set set_regs advance_rsp Instructions.put Nat.eqb];
  try exact I;try exact (proj2 Plan).
 all: try (destruct Plan as [Dst Plan];unfold Instructions.put;rewrite (proj2(Nat.eqb_neq _ _) Dst);tauto).
 destruct Plan as [_ Plan].
 change (stack_plan read pol (next_pc pc op) (w64(w64(regs s 4%nat-8)+8)) tail).
 unfold w64;rewrite Z.add_mod_idemp_l by lia;replace (regs s 4%nat-8+8) with (regs s 4%nat) by ring.
 rewrite Z.mod_small by apply W;exact Plan.
Qed.

Section Caller.
Variables (slide:Z) (images:list image) (pol:State.policy) (bank:nat->nat->bool).
Variable perm:G.permissions.
Hypothesis Text:BlockAccess.executable (G.executable perm) slide images.
Definition tied ip s carry c:=State.rip c=w64 ip /\ related s carry bank c.

Lemma one pc op tail s carry c : stack_plan (G.readable perm) pol pc (regs s 4%nat) (op::tail) -> decoded images pc op -> images_ok slide images c ->
 well_formed s -> tied (slide+pc) s carry c ->
 confined (fun x=>State.writable pol x=true) (caller_stores slide pc op s) ->
 let '(ip,mid):=caller_step slide pc op s in exists u,G.step perm pol c=Some u /\
   tied ip mid carry u /\ well_formed mid.
Proof.
 intros Plan [Valid Code] Im W [PC R] Safe.
 pose proof (agrees slide pc op s carry Valid) as Agreement.
 destruct (caller_step slide pc op s) as [ip mid];destruct Agreement as [loc [Exec At]].
 destruct (StepSim.step_sim _ (Images.fetch_valid _ _ _ _ Code) slide pc (size pc op) s carry bank c _ _ pol W R Exec Safe)
   as [u [Tick [End P]]].
 exists u;split.
 - rewrite (BlockAccess.fetched perm pol slide images pc _ _ c Im Text PC Code),<-Z.add_assoc;[exact Tick|].
   intros a n;rewrite (command_reads _ _ _ _ Valid),(rd_reg _ _ _ _ W R RSP);apply (planned_read _ pol _ _ _ tail Plan).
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
 stack_plan (G.readable perm) pol pc (regs s 4%nat) code ->
 certified images pc code -> runs child slide pc code s ret out -> images_ok slide images c ->
 well_formed s -> tied (slide+pc) s carry c ->
 exists n t,G.run perm pol n c=Some t /\ tied ret out None t.
Proof.
 induction code as [|op tl IH];intros pc s carry c ret out Plan Cert Trace Im W At.
 - contradiction.
 - destruct Cert as [Cert More].
   assert (Safe:confined (fun x=>State.writable pol x=true) (caller_stores slide pc op s)).
   { revert Plan;cbn [stack_plan];unfold caller_stores;destruct (op pc);intro Plan;
     try constructor;try constructor;intros x X;
       apply (Policy.permitted_in _ _ _ x (proj1 Plan));exact X. }
   pose proof (one pc op tl s carry c Plan Cert Im W At Safe) as One.
   cbn [runs] in Trace;remember (caller_step slide pc op s) as next eqn:Eq;destruct next as [dst mid].
   pose proof (planned_next _ pol _ _ _ _ _ _ _ W (proj1 Cert) Plan (eq_sym Eq)) as NextPlan.
   destruct One as (u & Tick & Input & WF).
   assert (After:images_ok slide images u).
   { eapply (images_after _ _ _ 1 c u);[exact Out|exact Im|apply (Permissions.run_erases perm);cbn [G.run];now rewrite Tick]. }
   pose proof (caller_fallthrough slide pc op s) as Fall;rewrite <-Eq in Fall;cbn [fst] in Fall.
   assert (Straight:dst=w64(slide+next_pc pc op) ->
     stack_plan (G.readable perm) pol (next_pc pc op) (regs mid 4%nat) tl ->
     runs child slide (next_pc pc op) tl mid ret out ->
     exists n t,G.run perm pol n c=Some t /\ tied ret out None t).
   { intros Addr Planned Rest;destruct Input as [IP Match];rewrite Addr,w64_idem in IP.
     destruct (IH _ _ carry u _ _ Planned More Rest After WF (conj IP Match)) as (n & t & Run & End).
     exists (S n),t;split;[cbn [G.run];now rewrite Tick|exact End]. }
   revert Fall NextPlan Trace;destruct (op pc);intros Fall NextPlan Trace;
     try solve [exact (Straight Fall NextPlan Trace)].
   + destruct Trace as (back & Call & Rest).
     destruct (invoke _ _ _ _ carry u Call After Input) as (n & v & Run & [IP Match] & Words & Stack).
     rewrite w64_idem in IP.
     destruct (IH (next_pc pc op) back None v _ _ ltac:(now rewrite Stack) More Rest
       (images_after _ _ _ _ _ _ Out After (Permissions.run_erases _ _ _ _ _ Run)) Words (conj IP Match)) as (k & t & Steps & End).
     exists (S(n+k)),t;split;[cbn [G.run];rewrite Tick;eapply Permissions.run_append;eassumption|exact End].
   + destruct Trace as [-> ->];exists 1%nat,u;split;[cbn [G.run];now rewrite Tick|].
     destruct Input as [IP Match];split;[exact IP|destruct Match;constructor;assumption || exact Logic.I].
Qed.
End Caller.
