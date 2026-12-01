From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.WordSemantics
 sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.StoreInstructions.
From Machine.core Require State Instr.
Import ListNotations. Local Open Scope Z_scope.

(* A sufficient instruction-level test that r survives. A decoded branch
   may still choose any target and all implicit RSP writes are included. *)
Definition keeps r op := let other d:=negb (Nat.eqb (gn d) r) in match op with
 | Instr.ALUrr Instr.Cmp _ _ _ | Instr.ALUri Instr.Cmp _ _ _ _=>true
 | Instr.ALUri _ _ d _ _ | Instr.ALUrr _ _ d _ | Instr.ALUrr8 _ d _ | Instr.MOVrm _ d _ | Instr.MOVrm8 d _
 | Instr.INC _ d | Instr.DEC _ d | Instr.NOT _ d | Instr.MOVri32 d _ | Instr.MOVri64 d _ | Instr.MOVrr _ d _
 | Instr.LEA d _ | Instr.CMOV _ _ d _ | Instr.SHIFT _ _ d _ | Instr.SHR1 _ d | Instr.MOVZXrr8 d _
 | Instr.MOVZXrm _ d _ | Instr.SETCC _ d=>other d
 | Instr.PUSH _ | Instr.CALL _ | Instr.RET=>other State.RSP
 | Instr.POP d=>other State.RSP && other d
 | _=>true end.

Lemma step_keeps r o off n op s c t ws : keeps r op=true ->
 step o off n op s c=Some(t,ws) -> regs(cpu_state t) r=regs s r.
Proof.
 rewrite step_interpret;unfold interpret;forms_with ltac:(cbn [interpret_at keeps]) op;intros K Run;try discriminate;
 try match type of Run with
 | context[option_map _ (qword_op ?a ?b ?i)]=>
   let V:=fresh in destruct (qword_op a b i) eqn:V;[apply qword_state in V|]
 | context[option_map _ ?x]=>destruct x as [[]|]
 | context[if ?b then _ else _]=>destruct b end;
 cbn [option_map] in Run;try discriminate;injection Run as <- <-;cbn [cpu_state];
 try reflexivity;change (gn State.RAX) with 0%nat in K;change (gn State.RSP) with 4%nat in K;
 try (apply negb_true_iff in K);
 try solve [cbn [with_zf regs set set_regs low_byte push push_words with_words returning];
   unfold advance_rsp,put;rewrite K;reflexivity];
 try match goal with V:_ /\ _ |- _=>exact (f_equal (fun f=>f r) (proj1 (proj2 V))) end.
 apply Bool.andb_true_iff in K as [SP D];apply negb_true_iff in SP,D.
 cbn [pop set set_regs with_words regs];unfold advance_rsp,put;rewrite D,SP;reflexivity.
Qed.

(* Decode only instruction starts reachable in the remaining step budget.
   Direct CALL uses an absolute 64-bit target. If execution continues in
   this image after the CALL, that address determines the same relative
   offset; leaving the image blocks a further single-image fetch. *)
Definition successors off n op:=let next:=off+Z.of_nat n in match op with
 | Instr.RET=>[] | Instr.JMP _ d | Instr.CALL d=>[next+d] | Instr.JCC _ _ d=>[next;next+d] | _=>[next] end.
Fixpoint checks_at r text off n:=match n with O=>true | S tail=>
 if off<?0 then true else match decode (skipn (Z.to_nat off) text) with None=>true | Some(w,op)=>
 if supported op then
 keeps r op && match tail with O=>true | S _=>
 forallb (fun dest=>(-2^62<?dest) && (dest<?2^62) && checks_at r text dest tail) (successors off w op) end
 else true end end.

(* A check that covers more than one instruction covers each successor. *)
Lemma checks_next r text off w op n d : 0<=off ->
 decode (skipn (Z.to_nat off) text)=Some(w,op) -> supported op=true -> In d (successors off w op) ->
 checks_at r text off (S (S n))=true -> checks_at r text d (S n)=true.
Proof.
 intros O D Sup I C;cbn [checks_at] in C;rewrite (proj2 (Z.ltb_ge off 0) O),D,Sup in C.
 apply andb_true_iff in C as [_ C];rewrite forallb_forall in C;specialize (C d I).
 repeat rewrite andb_true_iff in C;tauto.
Qed.

Lemma step_pc o pc w op s c t ws : step o pc w op s c=Some(t,ws) ->
 match loc t with Returned _=>True | Running d=>match op with
 | Instr.CALL rel=>d=word(o+(pc+Z.of_nat w+rel))-o
 | _=>In d (successors pc w op) end end.
Proof.
 rewrite step_interpret;forms op;intro S;try discriminate;
 try match type of S with
 | context[option_map _ ?x]=>destruct x as [[]|]
 | context[if ?b then _ else _]=>destruct b end;
 cbn [option_map] in S;try discriminate;injection S as <- <-;cbn [loc successors In];auto.
Qed.

Lemma continuing_offset o text off s c t ws : ScalarBytes.fetch o text (State (Running off) s c)=Some(t,ws) ->
 0<=off<Z.of_nat(length text).
Proof.
 unfold ScalarBytes.fetch;cbn [loc cf cpu_state];destruct(off<?0) eqn:N;[discriminate|].
 apply Z.ltb_ge in N;intro F;split;[exact N|].
 destruct (Z_lt_ge_dec off (Z.of_nat(length text)));[assumption|].
 rewrite skipn_all2 in F by lia;discriminate.
Qed.

Theorem run_keeps_at r o text : Z.of_nat(length text)<2^32 -> forall n off s c t ws,
 checks_at r text off n=true -> run n (ScalarBytes.fetch o text) (State (Running off) s c)=Some(t,ws) ->
 regs(cpu_state t) r=regs s r.
Proof.
 intro Len;induction n as [|n IH];intros off s c t ws X R;[injection R as <- <-;reflexivity|].
 cbn [run] in R;destruct(ScalarBytes.fetch o text (State (Running off) s c)) as [[mid own]|] eqn:F;[|discriminate].
 destruct(run n _ mid) as [[last tail]|] eqn:Rest;[|discriminate];injection R as <- <-.
 cbn [checks_at] in X;unfold ScalarBytes.fetch in F;cbn [loc cf cpu_state] in F;destruct(off<?0);[discriminate|].
 destruct(decode _) as [[width inst]|] eqn:D;[|discriminate].
 rewrite (step_supported _ _ _ _ _ _ _ F) in X;apply andb_true_iff in X as [K Next].
 pose proof(step_keeps _ _ _ _ _ _ _ _ _ K F) as Here;cbn [cpu_state] in Here.
 destruct n as [|n];[injection Rest as <- <-;exact Here|].
 destruct mid as [[d|ip] v cf];[|discriminate];cbn [cpu_state] in Here;rewrite <-Here.
 assert (Live:0<=d<Z.of_nat(length text)).
 { cbn [run] in Rest;destruct(ScalarBytes.fetch o text (State (Running d) v cf)) as [[u more]|] eqn:Fetch;[exact (continuing_offset _ _ _ _ _ _ _ Fetch)|discriminate]. }
 apply (IH d v cf last tail);[|exact Rest].
 rewrite forallb_forall in Next;pose proof(step_pc _ _ _ _ _ _ _ _ F) as PC;cbn [loc] in PC.
 destruct inst;try (specialize(Next d PC);repeat rewrite andb_true_iff in Next;tauto).
 specialize(Next (off+Z.of_nat width+rel) ltac:(cbn [successors In];auto)).
 repeat rewrite andb_true_iff in Next;destruct Next as [[Lo Hi] Good];apply Z.ltb_lt in Lo,Hi.
 rewrite <- (small_relative o (off+Z.of_nat width+rel) d ltac:(lia) ltac:(lia) (eq_sym PC));exact Good.
Qed.

