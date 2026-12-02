(* A register kernel split into procedures by direct calls. The route of
   [RegisterCalls] also lists the arithmetic instructions it passes; the
   checked run over that route leaves every lane as the lane evaluator
   computes it over that list, and returns through the saved return words.
   The run is constructed here, so a caller needs no other proof of it. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.assembly.Kernel.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Images.
From Machine.core.theory Require RegisterCalls BlockAccess Permissions.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.
Module R := RegisterCalls.

(* The route of [RegisterCalls.route] with the arithmetic it passes. *)
Fixpoint traced n depth images off (stack:list Z) : option (list instr*Z*list Z) :=
 match n with O=>Some([],off,stack) | S k=>
 match fetch images off with None=>None | Some(width,i)=>
 let next:=off+Z.of_nat width in
 match R.classify i with
 | R.Call rel=>if (length stack <? depth)%nat then traced k depth images (next+rel) (next::stack) else None
 | R.Return=>match stack with []=>None | ret::tail=>traced k depth images ret tail end
 | R.Arithmetic=>option_map (fun '(code,f,st)=>(i::code,f,st)) (traced k depth images next stack)
 | R.Unsupported=>None end end end.

(* What a kernel route leaves unchanged. *)
Definition kept base depth s t := (forall r,r<>RSP -> reg t r=reg s r) /\ zf t=zf s /\ cf t=cf s /\
 (forall k j,kbit t k j=kbit s k j) /\ (forall x,x<base-8*Z.of_nat depth \/ base<=x -> byte t x=byte s x).

(* A register operation reads no memory. *)
Lemma register_reads i : R.register_op i=true -> Instructions.reads i=[].
Proof.
 intro O;destruct i;try reflexivity;repeat match goal with v:vsrc |- _=>destruct v end;
 try reflexivity;cbn in O;discriminate.
Qed.
Lemma register_bits load1 load2 r i : R.register_op i=true ->
 Instructions.bits load1 r i=Instructions.bits load2 r i.
Proof. intro O;apply Instructions.bits_reads;[rewrite (register_reads _ O);intros ? ? []|reflexivity]. Qed.

Section Route.
Variables (perm:G.permissions) (pol:policy) (slide:Z) (images:list image) (base:Z) (depth:nat).
Hypotheses (immutable:readonly slide images pol)
 (code:BlockAccess.executable (G.executable perm) slide images)
 (space:0<=base-8*Z.of_nat depth /\ base<2^64)
 (read_stack:forall a,base-8*Z.of_nat depth<=a -> a+8<=base -> G.span_ok (G.readable perm) a 8=true)
 (write_stack:forall x,base-8*Z.of_nat depth<=x<base -> writable pol x=true).

Lemma kept_trans s u t : kept base depth s u -> kept base depth u t -> kept base depth s t.
Proof.
 intros (G1 & Z1 & C1 & K1 & B1) (G2 & Z2 & C2 & K2 & B2);repeat split.
 - intros r N;rewrite G2,G1 by exact N;reflexivity.
 - congruence.
 - congruence.
 - intros k j;rewrite K2;apply K1.
 - intros x X;rewrite B2,B1 by exact X;reflexivity.
Qed.

Theorem traced_run n : forall off stack prog finish remaining s,
 traced n depth images off stack=Some(prog,finish,remaining) -> forallb encodable prog=true ->
 images_ok slide images s -> rip s=w64(slide+off) -> (length stack<=depth)%nat ->
 reg s RSP=R.pointer base stack -> R.saved slide base stack s ->
 exists t,G.run perm pol n s=Some t /\ rip t=w64(slide+finish) /\
 reg t RSP=R.pointer base remaining /\ R.saved slide base remaining t /\ kept base depth s t /\
 forall load j z,lane t z j=Instructions.run load prog (fun r=>lane s r j) z.
Proof.
 induction n as [|n IH];intros off stack prog finish remaining s Route Enc M PC Size SP Stack.
 - injection Route as <- <- <-;exists s;repeat split;auto.
 - cbn [traced] in Route;destruct (fetch images off) as [[w i]|] eqn:F;[|discriminate].
   set (next:=off+Z.of_nat w) in *.
   assert (Step:forall u,exec pol i (slide+next) s=Some u -> Permissions.data_allowed (G.readable perm) s (slide+next) i ->
     G.step perm pol s=Some u /\ images_ok slide images u).
   { unfold next;rewrite Z.add_assoc;intros u E D;split.
     - rewrite (BlockAccess.fetched _ _ _ _ _ _ _ _ M code PC F D);exact E.
     - eapply (images_after _ _ pol 1 s u immutable M);cbn [run].
       rewrite (fetch_step _ _ pol _ _ _ _ M PC F),E;reflexivity. }
   pose proof (R.classification i) as Kind;destruct (R.classify i);try discriminate.
   + destruct (traced n depth images next stack) as [[[tail f] st]|] eqn:Rest;[|discriminate].
     injection Route as <- <- <-;cbn [forallb] in Enc;apply andb_true_iff in Enc as [E1 Enc].
     destruct (step_kernel pol (slide+next) s i E1) as (u & E & Same & IP & Lanes).
     destruct (Step u E) as [One Mu];[intros a k;rewrite (R.registers_read _ _ _ Kind);intros []|].
     destruct Same as (Gu & Ku & Zu & Cu & Bu).
     destruct (IH _ _ _ _ _ u Rest Enc Mu IP Size ltac:(rewrite Gu;exact SP)
       (R.saved_above _ _ _ _ _ Stack (fun x _=>Bu x))) as (t & Run & End & Top & Saved & Keep & Out).
     exists t;cbn [G.run];rewrite One;split;[exact Run|split;[exact End|split;[exact Top|split;[exact Saved|split]]]].
     * eapply kept_trans;[|exact Keep];repeat split;auto.
     * intros load j z;rewrite (Out load);cbn [Instructions.run];apply Instructions.run_ext;[reflexivity|].
       intro r;rewrite Lanes;unfold put;destruct (Nat.eqb _ r);[apply register_bits|reflexivity].
       destruct i;try discriminate;exact Kind.
   + subst i;destruct (Nat.ltb_spec (length stack) depth) as [Fits|];[|discriminate].
     set (slot:=R.pointer base (next::stack)).
     assert (Low:base-8*Z.of_nat depth<=slot /\ slot+8<=base) by (unfold slot,R.pointer;cbn [length];lia).
     assert (Allowed:permitted pol slot 8=true) by (apply forallb_forall;intros k K;apply in_seq in K;apply write_stack;lia).
     assert (At:w64(reg s RSP-8)=slot) by (rewrite SP;unfold slot,R.pointer in *;cbn [length] in *;rewrite w64_small;lia).
     set (u:=with_pc (set_reg (with_mem s (write_mem (mem s) slot 8 (byte_of (slide+next)))) RSP slot) (slide+next+rel)).
     assert (E:exec pol (CALL rel) (slide+next) s=Some u) by (cbn [exec];rewrite At;unfold store;now rewrite Allowed).
     destruct (Step u E) as [One Mu];[intros a k [] |].
     destruct (R.push_frame pol slide base depth space next stack rel s u Fits SP Stack E) as (IP & Top & Saved).
     destruct (IH _ _ _ _ _ u Route Enc Mu IP ltac:(cbn [length];lia) Top Saved) as (t & Run & End & Top' & Saved' & Keep & Out).
     exists t;cbn [G.run];rewrite One;split;[exact Run|split;[exact End|split;[exact Top'|split;[exact Saved'|split]]]].
     * eapply kept_trans;[|exact Keep];unfold u;repeat split.
       -- intros r N;rewrite reg_with_pc,reg_set_reg_other by congruence;reflexivity.
       -- intros x X;rewrite byte_with_pc,byte_set_reg,byte_with_mem,write_mem_out;[reflexivity|lia].
     * intros load j z;rewrite (Out load);apply Instructions.run_ext;reflexivity.
   + subst i;destruct stack as [|ret tail];[discriminate|].
     set (u:=with_pc (set_reg s RSP (w64 (reg s RSP+8))) (load 8 s (reg s RSP))).
     destruct (Step u eq_refl) as [One Mu].
     { unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;rewrite SP.
       apply read_stack;unfold R.pointer;cbn [length] in *;lia. }
     destruct (R.pop_frame pol slide base depth space ret tail (slide+next) s u Size SP Stack eq_refl) as (IP & Top & Saved).
     destruct (IH _ _ _ _ _ u Route Enc Mu IP ltac:(cbn [length] in Size;lia) Top Saved) as (t & Run & End & Top' & Saved' & Keep & Out).
     exists t;cbn [G.run];rewrite One;split;[exact Run|split;[exact End|split;[exact Top'|split;[exact Saved'|split]]]].
     * eapply kept_trans;[|exact Keep];unfold u;repeat split.
       intros r N;rewrite reg_with_pc,reg_set_reg_other by congruence;reflexivity.
     * intros load j z;rewrite (Out load);apply Instructions.run_ext;reflexivity.
Qed.
End Route.
