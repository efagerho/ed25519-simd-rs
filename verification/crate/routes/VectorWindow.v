From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Instr.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.WordSemantics
 sym.regions.WordBounds sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.regions.MemoryGeometry core.theory.WriteTrace.
Import ListNotations. Local Open Scope Z_scope.

(* The domain of a straight-line block with fixed GPRs. The decoded memory
   operand determines alignment and the write range. Other accepted
   instructions write only vector registers. *)
Definition accepts b lo hi op := match op with
 | Instr.VPBROADCASTQm _ (Instr.RipRel _)
 | Instr.VBIN (Instr.VPADDQ | Instr.VPSUBQ) _ O false _ (Instr.VMem (Instr.Mem _ None _))
 | Instr.VBIN Instr.VPSUBQ _ O false _ (Instr.VBcst (Instr.RipRel _))
 | Instr.VSHIFT _ _ _ _ | Instr.VMOV true _ O false (Instr.VReg _)=>true
 | Instr.VBIN op _ O false _ (Instr.VReg _)=>match op with
   | Instr.VPMINUQ | Instr.VPUNPCKLQDQ | Instr.VPUNPCKHQDQ=>false | _=>true end
 | Instr.VMOV true _ O false (Instr.VMem (Instr.Mem g None dd))
 | Instr.VMOVstore true (Instr.Mem g None dd) O _=>Nat.eqb (gn g) b && (disp_x64 dd mod 64=?0) &&
                  (lo<=?disp_x64 dd) && (disp_x64 dd+64<=?hi)
 | _=>false end.
Fixpoint scan text b lo hi off n := match n with O=>Some off | S k=>
 if off<?0 then None else match ScalarBytes.decode (skipn (Z.to_nat off) text) with
 | Some(width,i)=>if accepts b lo hi i then scan text b lo hi (off+Z.of_nat width) k else None
 | None=>None end end.
Definition interval a lo hi x:=a+lo<=x<a+hi.

Lemma next o off n op b lo hi a s c : accepts b lo hi op=true ->
 regs s b=a -> a mod 64=0 -> 0<=a+lo -> a+hi<=2^64 ->
 exists t ws,step o off n op s c=Some(State (Running(off+Z.of_nat n)) t c,ws) /\
 regs t=regs s /\ confined (interval a lo hi) ws.
Proof.
 intros Check Base Al L H;rewrite step_interpret;unfold interpret;revert Check;
 forms_with ltac:(cbn [interpret_at accepts]) op;intro Check;try discriminate;
 try (rewrite qword_op_at;cbn [qword_at option_map]);
 try solve [do 2 eexists;repeat split;constructor].
 all: repeat rewrite andb_true_iff in Check;destruct Check as [[[Reg A] Low] High];
   apply Nat.eqb_eq in Reg;apply Z.eqb_eq in A;apply Z.leb_le in Low,High;rewrite Reg,Base;
   match goal with |-context[word (?p+disp_x64 ?d)]=>
     assert (Addr:word(p+disp_x64 d)=p+disp_x64 d) by (apply word_fits;unfold word64;lia);
     assert (Align:(p+disp_x64 d) mod 64=0) by (rewrite Z.add_mod,Al,A by lia;reflexivity);
     rewrite ?Addr,Align end;
   do 2 eexists;(split;[reflexivity|split;[reflexivity|]]);
   first [apply Forall_nil|constructor;[|constructor];
     intros x X;unfold touches in X;cbn [address size vector] in X;unfold interval;lia].
Qed.

Theorem execute o text b lo hi a : forall n off last s c,
 scan text b lo hi off n=Some last -> regs s b=a -> a mod 64=0 -> 0<=a+lo -> a+hi<=2^64 ->
 exists t ws,run n (ScalarBytes.fetch o text) (State (Running off) s c)=
   Some(State (Running last) t c,ws) /\ regs t=regs s /\ confined (interval a lo hi) ws.
Proof.
 induction n as [|n IH];intros off last s c Scan Base Al L H.
 - injection Scan as <-;exists s,[];repeat split;constructor.
 - cbn [scan] in Scan;destruct (off<?0) eqn:Pos;try discriminate.
   destruct (ScalarBytes.decode _) as [[w op]|] eqn:Bytes;try discriminate.
   destruct (accepts _ _ _ _) eqn:Ok;try discriminate.
   destruct(next o off w _ _ _ _ _ s c Ok Base Al L H) as [mid [own [Step [G Safe]]]].
   destruct(IH _ _ mid c Scan ltac:(now rewrite G) Al L H) as [t [tail [Run [Regs Rest]]]].
   exists t,(own++tail);split.
   + cbn [run ScalarBytes.fetch loc cpu_state cf];rewrite Pos,Bytes,Step,Run;reflexivity.
   + split;[now rewrite Regs,G|apply Forall_app;auto].
Qed.

(* Bound the vector registers overwritten by a straight-line block. Stores
   preserve the entire register file even when their source is a high ZMM. *)
Definition writes_below (first:nat) op := match op with
 | Instr.VMOVstore true (Instr.Mem _ None _) O _=>true
 | Instr.VPBROADCASTQm d (Instr.RipRel _)
 | Instr.VMOV true d O false (Instr.VReg _ | Instr.VMem _) | Instr.VSHIFT _ d _ _
 | Instr.VBIN (Instr.VPADDQ | Instr.VPSUBQ) d O false _ (Instr.VMem (Instr.Mem _ None _))
 | Instr.VBIN Instr.VPSUBQ d O false _ (Instr.VBcst (Instr.RipRel _))=>(d<?first)%nat
 | Instr.VBIN op d O false _ (Instr.VReg _)=>match op with
   | Instr.VPMINUQ | Instr.VPUNPCKLQDQ | Instr.VPUNPCKHQDQ=>false | _=>(d<?first)%nat end
 | _=>false end.
Fixpoint check_registers text first off n := match n with O=>true | S k=>
 if off<?0 then false else match ScalarBytes.decode (skipn (Z.to_nat off) text) with
 | Some(width,i)=>writes_below first i && check_registers text first (off+Z.of_nat width) k
 | None=>false end end.

Lemma upper_step first o off n op s c t ws : writes_below first op=true -> step o off n op s c=Some(t,ws) ->
 loc t=Running(off+Z.of_nat n) /\ forall j r,(first<=r)%nat -> vectors(cpu_state t) j r=vectors s j r.
Proof.
 rewrite step_interpret;unfold interpret;forms_with ltac:(cbn [interpret_at writes_below]) op;
 intros D R;try discriminate;
 try (rewrite qword_op_at in R;cbn [qword_at option_map] in R);
 try match type of R with context[if ?b then _ else _]=>destruct b;try discriminate end;
 cbn [option_map] in R;injection R as <- <-;(split;[reflexivity|]);try reflexivity;
 intros j high H;cbn [cpu_state vectors vector_dest];unfold Instructions.put;apply Nat.ltb_lt in D;
 match goal with |- context[Nat.eqb ?dst high]=>rewrite (proj2 (Nat.eqb_neq dst high) ltac:(lia));reflexivity end.
Qed.

Theorem upper_registers o text first : forall n off s c t ws,
 check_registers text first off n=true ->
 run n (ScalarBytes.fetch o text) (State (Running off) s c)=Some(t,ws) ->
 forall j r,(first<=r)%nat -> vectors(cpu_state t) j r=vectors s j r.
Proof.
 induction n as [|n IH];intros off s c t ws C Run.
 - injection Run as <- <-;reflexivity.
 - cbn [check_registers] in C;cbn [run ScalarBytes.fetch loc cpu_state cf] in Run.
   destruct (off<?0);try discriminate;destruct (ScalarBytes.decode _) as [[w op]|];try discriminate.
   apply andb_true_iff in C as [K Tail];destruct(step _ _ _ _ _ _) as [[u prefix]|] eqn:S0;try discriminate.
   destruct(upper_step _ _ _ _ _ _ _ _ _ K S0) as [At Same].
   destruct u as [pc mid mcf];cbn [loc] in At;subst pc.
   destruct(run _ _ _) as [[v more]|] eqn:Next;try discriminate;injection Run as <- <-.
   intros j r H;rewrite (IH _ _ _ _ _ Tail Next j r H);apply Same,H.
Qed.
