From Machine.core Require Bits.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.assembly.QwordRegister sym.cursors.LinkedCalls
 sym.cursors.WordSemantics sym.cursors.ScalarBytes sym.cursors.InstructionRoute sym.cursors.MappedFetch.
From Machine Require sym.assembly.VectorMoves sym.cursors.Correspond.
From Machine.core Require Instr Encode.
From Machine.core.theory Require Basics.
Import ListNotations. Local Open Scope Z_scope.

(* The scalar view of a straight-line block shares its arithmetic with the
   instruction interpreter. Only instructions which act independently on each
   lane have a projection here. *)
Inductive operation := Arithmetic (i:Instructions.instruction) | BitOr (dst a b:nat)
 | WithMemory (subtract:bool) (dst src base:nat) (disp:Z).
Definition native i : Instr.instr := match i with Arithmetic i=>i | BitOr d a b=>Or d a b
 | WithMemory sub d a b disp=>MemoryArithmetic sub d a b disp end.
Definition width i := length (Encode.encode (native i)).
(* Arithmetic names a register form the interpreter evaluates lane by lane;
   a memory operand names one of the sixteen general registers. *)
Definition admitted i := match i with Arithmetic i=>lanewise i | BitOr _ _ _=>true
 | WithMemory _ _ _ b _=>(b<?16)%nat end.
Fixpoint route pc code := match code with
 | []=>[] | i::rest=>(pc,width i,native i)::route (pc+Z.of_nat(width i)) rest end.
Fixpoint after pc code := match code with
 | []=>pc | i::rest=>after (pc+Z.of_nat(width i)) rest end.
Definition lane_step load (r:nat->Z) i := match i with
 | Arithmetic i=>put r (Instructions.destination i) (bits load r i)
 | BitOr d a b=>put r d (word (Z.lor (r a) (r b)))
 | WithMemory sub d a b disp=>put r d ((if sub then Bits.vpsubq else Bits.vpaddq) (r a) (load b disp)) end.
Fixpoint lane load r code := match code with
 | []=>r | i::rest=>lane load (lane_step load r i) rest end.

Theorem execute origin text code pc s carry : linked text (route pc code) -> forallb admitted code=true ->
 exists t,run (length code) (ScalarBytes.fetch origin text) (State (Running pc) s carry)=
  Some(State (Running (after pc code)) t carry,[]) /\
 regs t=regs s /\ mem t=mem s /\ flag t=flag s /\
 forall j,vectors t j=lane (vector_load s j) (vectors s j) code.
Proof.
 revert pc s;induction code as [|i rest IH];intros pc s Bound Ok.
 - exists s;repeat split;reflexivity.
 - apply andb_true_iff in Ok as [Op Ok].
   unfold linked in Bound;cbn [route] in Bound;inversion Bound as [|h tail Entry Tail];subst;destruct Entry as [Pos Dec].
   set (next:=pc+Z.of_nat(width i)).
   assert (One:exists mid,step origin pc (width i) (native i) s carry=
     Some(State (Running next) mid carry,[]) /\ regs mid=regs s /\ mem mid=mem s /\
     flag mid=flag s /\ forall j,vectors mid j=lane_step (vector_load s j) (vectors s j) i).
   { destruct i as [i|d a b|sub d a b disp];cbn [admitted native] in Op|-*.
     - rewrite (step_lanewise _ _ _ _ _ _ Op);eexists;repeat split;reflexivity.
     - eexists;repeat split;reflexivity.
     - apply Nat.ltb_lt in Op;rewrite step_interpret;unfold interpret,MemoryArithmetic,VectorMoves.core_mem.
       destruct sub;cbn [interpret_at option_map];rewrite qword_op_at;cbn [qword_at option_map];
       rewrite Correspond.gn_gpr_nat,disp_x64_value,Basics.disp_value_for by (exact Op || lia);
       eexists;repeat split;reflexivity. }
   destruct One as [mid [Step [Regs [Mem [Flag V]]]]].
   destruct (IH next mid Tail Ok) as [t [Run [Rt [Mt [Ft Value]]]]].
   exists t;split.
   + cbn [length run ScalarBytes.fetch loc cpu_state cf]. rewrite (proj2(Z.ltb_ge _ _) Pos),Dec,Step,Run;reflexivity.
   + split;[now rewrite Rt,Regs|split;[now rewrite Mt,Mem|split;[now rewrite Ft,Flag|]]].
     intro j;rewrite Value,V;cbn [lane]. unfold vector_load;now rewrite Mem,Regs.
Qed.

Lemma arithmetic_lane load r code :
 lane load r (map Arithmetic code)=Instructions.run load code r.
Proof. revert r;induction code as [|i tail IH];intro r;cbn [map lane lane_step Instructions.run];auto. Qed.

Definition same_instr (a b:Instr.instr) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.

Fixpoint checks text pc code := match code with
 | []=>true | i::rest=>match ScalarBytes.decode (skipn (Z.to_nat pc) text) with
   | Some(n,ins)=>if same_instr ins (native i) then
      (0<=?pc) && admitted i && checks text (pc+Z.of_nat n) rest else false
   | None=>false end end.
Lemma checks_route text code pc : checks text pc code=true ->
 linked text (route pc code) /\ forallb admitted code=true.
Proof.
 revert pc;induction code as [|i rest IH];intros pc H;[split;[constructor|reflexivity]|].
 cbn [checks] in H;destruct (ScalarBytes.decode _) as [[n ins]|] eqn:D;try discriminate.
 destruct (same_instr ins (native i)) as [->|];try discriminate.
 apply Bool.andb_true_iff in H as [A H];apply Bool.andb_true_iff in A as [Pos Op].
 assert (Size:n=width i) by exact (proj1 (proj2 (Basics.decode_sound _ _ _ D))).
 subst n;destruct (IH _ H) as [L Ok];split;[|cbn [forallb];now rewrite Op].
 constructor;[split;[apply Z.leb_le,Pos|exact D]|exact L].
Qed.
