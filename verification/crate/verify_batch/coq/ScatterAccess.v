(* Scatter reads a bounded metadata record and the caller's return word.
   Both error exits obey the same footprint as a successful scatter. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.WordSemantics sym.regions.WordBounds
 sym.cursors.ScalarBytes sym.cursors.ScalarWords sym.regions.MemoryGeometry.
From Machine.core Require Bits State Step.
From Machine.core.theory Require Permissions Basics Images.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.FetchAccess sym.cursors.CursorProgram.
From Ed25519Simd.Zip215 Require ScatterTrace ScatterBytes.
From Ed25519Simd.VerifyBatch Require Import Return LoadedImage Scattered.
Import ListNotations. Local Open Scope Z_scope.
Module S:=Zip215.ScatterTrace.
Module G:=Machine.core.Access.
Local Notation code:=Zip215.ScatterBytes.symbol_bytes.

Definition permissions origin meta top:=G.Permissions (Permissions.within origin (Z.of_nat(length code)))
 (fun x=>Permissions.within meta 80 x || Permissions.within top 8 x).

(* RCX holds the active count. The first unsigned comparison and then the
   loop comparison keep R8 below eight whenever either indexed load runs. *)
Definition guard l s c :=
 let active:=word (regs s 1%nat) in let lane:=regs s 8%nat in
 match l with
 | S.Above=>flag s=Some(active=?8) /\ c=Some(active<?8)
 | S.Clear=>active<=8
 | S.Test | S.Empty=>active<=8 /\ lane=0
 | S.Index | S.Compare | S.Guard | S.Byte | S.Mask | S.Write | S.Shift | S.Increment=>
     active<=8 /\ 0<=lane<8
 | S.More=>active<=8 /\ 0<=lane<=8
 | S.Again=>active<=8 /\ 0<=lane<=8 /\ c=Some(word lane<?active)
 | _=>True end.
Definition invariant meta top st:=match loc st with
 | Returned _=>True
 | Running off=>exists l,off=S.offset l /\ regs(cpu_state st) 7%nat=meta /\
   regs(cpu_state st) 4%nat=top /\ guard l (cpu_state st) (cf st) end.

Lemma preserved origin meta top st t ws : invariant meta top st ->
 ScalarBytes.fetch origin code st=Some(t,ws) -> invariant meta top t.
Proof.
 destruct st as [[off|back] s c];[|discriminate].
 intros (l & At & DI & SP & Guard) Run.
 cbn [cpu_state cf] in *.
 subst off;rewrite S.fetched in Run;destruct l;
 match type of Run with context [S.fetch_at ?l]=>let op:=eval vm_compute in (S.fetch_at l) in change (S.fetch_at l) with op in Run end;
 cbn [step S.offset eval_condition] in Run;cbn [guard] in Guard.
 all: try match type of Guard with _ /\ _ /\ ?carry=Some _ =>destruct Guard as [Small [Bound ->]] | _ /\ ?carry=Some _=>destruct Guard as [ZF ->];rewrite ZF in Run end.
 all: repeat match type of Run with context [option_map _ ?v]=>destruct v as [[]|] eqn:Cond;cbn [option_map] in Run;try discriminate end.
 all: cbn [option_map] in Run.
  all: injection Run as <- <-;try exact I.
 all: unfold invariant;cbn [loc cpu_state cf].
 all: S.successor_at;split;[exact DI|split;[exact SP|]].
 all: cbn [guard];try exact Guard;try exact I;try solve [repeat split;reflexivity || lia].
 all: try (destruct Guard as [Small Bound];split;[exact Small|]; change (0<=word (regs s 8%nat+1)<=8);rewrite word_fits;unfold word64;lia).
 - injection Cond as H;apply negb_false_iff in H;apply orb_true_iff in H as [Eq|Lt];
     [apply Z.eqb_eq in Eq|apply Z.ltb_lt in Lt];lia.
 - exact (conj Guard eq_refl).
 - exact (conj (proj1 Guard) (conj (proj2 Guard) eq_refl)).
 - injection Cond as H;apply Z.ltb_lt in H;rewrite Basics.w64_small in H by lia;lia.
Qed.

Lemma read_meta origin meta top a n : fits64 meta 80 -> meta<=a -> a+Z.of_nat n<=meta+80 ->
 G.span_ok (G.readable (permissions origin meta top)) a n=true.
Proof.
 intros [Lo Hi] A B;eapply Permissions.span_weaken;[|exact (Permissions.span_within meta 80 _ _ Lo Hi A B)].
 intros x X;apply orb_true_iff;now left.
Qed.
Lemma read_return origin meta top : fits64 top 8 ->
 G.span_ok (G.readable (permissions origin meta top)) top 8=true.
Proof.
 intros [Lo Hi];eapply Permissions.span_weaken;[|apply (Permissions.span_within top 8);lia].
 intros x X;apply orb_true_iff;now right.
Qed.

Lemma operands origin meta top off s cf ks c : fits64 meta 80 -> fits64 top 8 ->
 invariant meta top (State (Running off) s cf) -> well_formed s -> related s cf ks c ->
 exists n i,Images.fetch [(0,code)] off=Some(n,i) /\
 Permissions.data_allowed (G.readable (permissions origin meta top)) c (origin+off+Z.of_nat n) i.
Proof.
 intros Meta Stack (l & At & DI & SP & Bound) W Rel;subst off;cbn [cpu_state ScalarBytes.cf] in *.
 destruct l;match goal with |- exists _ _,Images.fetch ?images ?off= _ /\ _=>
    let d:=eval vm_compute in (Images.fetch images off) in
    lazymatch d with Some (?n,?i)=>exists n,i;split;[reflexivity|] end end.
 all: unfold Permissions.data_allowed;cbn [G.operand_reads];try contradiction;apply Permissions.single_span.
 all: unfold Step.ea;cbn [Instr.tuple Step.disp_value];
   rewrite !(rd_reg _ _ _ _ W Rel);change (ScalarBytes.gn State.RSP) with 4%nat;change (ScalarBytes.gn State.RDI) with 7%nat;
   change (ScalarBytes.gn State.R8) with 8%nat;cbn [Instr.scale_factor].
 all: try (rewrite SP;apply read_return,Stack).
 all: rewrite DI;apply read_meta;[exact Meta| |];destruct Meta as [Lo Hi];
   cbn [guard Z.of_nat] in *;rewrite Basics.w64_small by lia;lia.
Qed.

Theorem returned pol bias e p q ks c :
 LoadedImage.environment pol bias e -> CursorProgram.at_cursor e (writable e) p ks c ->
 accounted e (writable e) q -> ip p=bias+Zip215.ScatterBytes.address ->
 regs(machine p) 7%nat=Rows.frame e+856 -> regs(machine p) 4%nat=Rows.frame e-8 ->
 Scattered.execute bias p=Some q ->
 exists n t,(n<=88)%nat /\ G.run (permissions (bias+Zip215.ScatterBytes.address)
   (Rows.frame e+856) (Rows.frame e-8)) (store_policy e) n c=Some t /\
 CursorProgram.at_cursor e (writable e) q ks t.
Proof.
 intros [P I] [PC [W [Paid Rel]]] End At DI SP Run.
 set (o:=bias+Zip215.ScatterBytes.address) in *;set (meta:=Rows.frame e+856) in *;set (top:=Rows.frame e-8) in *.
 pose proof (LoadedImage.scatter pol) as Member.
 pose proof (proj1 (LoadedImage.symbols _ _ _ _ I _ _ Member)) as Fit.
 destruct (stack_ok _ P) as [[Lo Hi] _].
 assert (Meta:fits64 meta 80) by (unfold fits64,meta,Rows.frame,sp in *;lia).
 assert (Stack:fits64 top 8) by (unfold fits64,top,Rows.frame,sp in *;lia).
 destruct (FetchAccess.returning o code (permissions o meta top) (store_policy e) (writable e)
   (fun x=>proj2(store_policy_spec e x)) Fit ltac:(intros j J;apply Permissions.within_spec;lia) (invariant meta top) (preserved o meta top)
   (fun off s cf ks' u=>operands o meta top off s cf ks' u Meta Stack)
   88 e p q ks c (LoadedImage.symbol_available I Member) Paid End W Rel PC
   ltac:(rewrite At,Z.sub_diag;exists S.Count;exact (conj eq_refl (conj DI (conj SP Logic.I)))) Run)
   as (n & t & N & Checked & Out & Back).
 exists n,t;split;[exact N|split;[exact Checked|]].
   exact (conj Back (conj (ScalarWords.returning_wf _ _ _ _ _ W Run) (conj End Out))).
Qed.
