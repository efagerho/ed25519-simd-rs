From Machine.sym Require Trace.
From Machine.core Require Bits.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.StoreInstructions
 sym.cursors.WordSemantics sym.regions.ByteMemory sym.regions.FlatMemory core.theory.WriteTrace.
From Machine Require sym.assembly.QwordRegister sym.assembly.VectorMoves sym.packing.IndexedLoads.
From Machine.core.theory Require Basics.
From Machine.core Require State Instr Decode Step.
Import ListNotations. Local Open Scope Z_scope.

(* Scalar and vector-move forms used by scatter and the batch wrapper.
   The PC is a byte offset in the linked text. RET yields an absolute IP. *)
Notation condition := Instr.cond (only parsing).
Notation Equal := Instr.CondE (only parsing).
Notation Unequal := Instr.CondNE (only parsing).
Notation Below := Instr.CondB (only parsing).
Notation AtLeast := Instr.CondAE (only parsing).
Notation Above := Instr.CondA (only parsing).

Notation gn := WordSemantics.gn (only parsing).

(* The core decoder sees the same fifteen bytes it fetches at run time. *)
Definition decode (bs : list Z) : option (nat * Instr.instr) := Decode.decode (firstn 15 bs).

(* Operands as the interpreter reads them: the number of a register, a
   displacement in bytes at tuple size 1, 32 or 64, an index register with
   its factor, and tests on a register pair or an immediate. Each is a match
   on its argument alone, so that it reduces on a closed operand. *)
Definition reg_number (r : State.gpr) : nat :=
 match r with
 | State.RAX => 0 | State.RCX => 1 | State.RDX => 2 | State.RBX => 3
 | State.RSP => 4 | State.RBP => 5 | State.RSI => 6 | State.RDI => 7
 | State.R8 => 8 | State.R9 => 9 | State.R10 => 10 | State.R11 => 11
 | State.R12 => 12 | State.R13 => 13 | State.R14 => 14 | State.R15 => 15
 end%nat.
Definition disp_x1 (d : Instr.disp) : Z :=
 match d with Instr.NoDisp => 0 | Instr.Disp8 x | Instr.Disp32 x => x end.
Definition disp_x32 := Eval cbv beta iota delta [Z.mul Pos.mul] in
 fun d : Instr.disp => match d with Instr.NoDisp => 0 | Instr.Disp8 x => 32*x | Instr.Disp32 x => x end.
Definition disp_x64 := Eval cbv beta iota delta [Z.mul Pos.mul] in
 fun d : Instr.disp => match d with Instr.NoDisp => 0 | Instr.Disp8 x => 64*x | Instr.Disp32 x => x end.
Definition scaled_index (g : State.gpr -> nat) (ix : option (State.gpr * Instr.scale)) : option (nat * Z) :=
 match ix with Some (i, sc) => Some (g i, Instr.scale_factor sc) | None => None end.
Definition same_reg (a b : State.gpr) : bool :=
 match a, b with
 | State.RAX, State.RAX | State.RCX, State.RCX | State.RDX, State.RDX | State.RBX, State.RBX
 | State.RSP, State.RSP | State.RBP, State.RBP | State.RSI, State.RSI | State.RDI, State.RDI
 | State.R8, State.R8 | State.R9, State.R9 | State.R10, State.R10 | State.R11, State.R11
 | State.R12, State.R12 | State.R13, State.R13 | State.R14, State.R14 | State.R15, State.R15 => true
 | _, _ => false end.
Definition is_one (imm : Z) : bool := match imm with 1 => true | _ => false end.
Definition unsigned64 (imm : Z) : Z := match imm with Zneg _ => word imm | _ => imm end.
Definition source_index (b : State.gpr) : bool := match b with State.RSI | State.RDI => true | _ => false end.

Lemma reg_number_gn r : reg_number r = gn r.
Proof. now destruct r. Qed.
Lemma scaled_index_gn ix : scaled_index reg_number ix = scaled_index gn ix.
Proof. destruct ix as [[]|]; cbn [scaled_index]; now rewrite ?reg_number_gn. Qed.
Lemma disp_x1_value d : disp_x1 d = Step.disp_value 1 d.
Proof. destruct d; cbn [disp_x1 Step.disp_value]; lia. Qed.
Lemma disp_x32_value d : disp_x32 d = Step.disp_value 32 d.
Proof. destruct d as [|x|x]; [reflexivity|cbn [Step.disp_value]; now rewrite Z.mul_comm|reflexivity]. Qed.
Lemma disp_x64_value d : disp_x64 d = Step.disp_value 64 d.
Proof. destruct d as [|x|x]; [reflexivity|cbn [Step.disp_value]; now rewrite Z.mul_comm|reflexivity]. Qed.
Lemma same_reg_eqb a b : same_reg a b = State.gpr_eqb a b.
Proof. now destruct a, b. Qed.
Lemma same_reg_refl r : same_reg r r = true.
Proof. now destruct r. Qed.
Lemma is_one_eqb imm : is_one imm = (imm =? 1).
Proof. now destruct imm as [|[]|]. Qed.
Lemma unsigned64_word imm : imm < 2^64 -> unsigned64 imm = word imm.
Proof. intro B. destruct imm; cbn [unsigned64]; try reflexivity. symmetry. apply Z.mod_small. lia. Qed.

Definition effective s (b : nat) (ix : option (nat*Z)) (d : Z) := match ix with
 | Some (i,k) => word (regs s b+regs s i*k+d)
 | None => word (regs s b+0+d) end.
Definition low_byte s d v := set s d (regs s d-regs s d mod 256+v mod 256).
Definition with_zf s z := CPU (regs s) (vectors s) (Some z) (mem s).
Inductive location := Running (off:Z) | Returned (ip:Z).
Record state := State { loc:location; cpu_state:cpu; cf:option bool }.
Notation eval_condition := Step.condition_flags (only parsing).
Definition vector_dest s r (v:nat->Z) := CPU (regs s) (fun j=>put (vectors s j) r (v j)) (flag s) (mem s).
Definition vector_load s j b d := read_word (mem s) (word(regs s b+d)+8*Z.of_nat j).

(* Register arithmetic on eight qword lanes, with the general registers
   numbered by [g]. [next] is the address after the instruction. Any other
   instruction has no result. *)
Definition qword_at (g : State.gpr -> nat) next s (i : Instr.instr) :=
 let alu := Some (vector_dest s (Instructions.destination i) (fun j=>bits (vector_load s j) (vectors s j) i)) in
 match i with
 | Instr.VBIN op d O false a (Instr.VReg b) =>
   match op with
   | Instr.VPADDQ | Instr.VPSUBQ | Instr.VPMULLQ | Instr.VPXORQ | Instr.VPANDQ
   | Instr.VPMADD52LUQ | Instr.VPMADD52HUQ => alu
   | Instr.VPORQ => Some (vector_dest s d (fun j=>word (Z.lor (vectors s j a) (vectors s j b))))
   | Instr.VPERMT2Q => Some (vector_dest s d (fun j=>
       let k:=vectors s j a mod 16 in vectors s (Z.to_nat (k mod 8)) (if k<?8 then d else b)))
   | _ => None
   end
 | Instr.VBIN Instr.VPADDQ d O false a (Instr.VMem (Instr.Mem b None dd)) =>
   Some (vector_dest s d (fun j=>Bits.vpaddq (vectors s j a) (vector_load s j (g b) (disp_x64 dd))))
 | Instr.VBIN Instr.VPSUBQ d O false a (Instr.VMem (Instr.Mem b None dd)) =>
   Some (vector_dest s d (fun j=>Bits.vpsubq (vectors s j a) (vector_load s j (g b) (disp_x64 dd))))
 | Instr.VBIN Instr.VPSUBQ d O false a (Instr.VBcst (Instr.RipRel rel)) =>
   let v:=read_word (mem s) (word (next+rel)) in
   Some (vector_dest s d (fun j=>Bits.vpsubq (vectors s j a) v))
 | Instr.VSHIFT _ _ _ _ | Instr.VMOV true _ O false (Instr.VReg _) => alu
 | Instr.VMOV true d O false (Instr.VMem (Instr.RipRel rel)) => let addr:=word (next+rel) in
   if addr mod 64=?0 then Some (vector_dest s d (fun j=>read_word (mem s) (addr+8*Z.of_nat j))) else None
 | _ => None
 end.

(* [qword_op] is [qword_at] with the operand functions unfolded. *)
Definition qword_op := Eval cbv beta delta [qword_at reg_number disp_x64] in qword_at reg_number.
(* Split the instruction of [qword_at] in the goal. *)
Ltac qword_forms i := destruct i;try discriminate;cbn [qword_at];
 repeat match goal with |-context[match ?x with _=>_ end]=>is_var x;destruct x end.
Lemma qword_op_at next s i : qword_op next s i=qword_at gn next s i.
Proof.
 change (qword_at reg_number next s i=qword_at gn next s i).
 destruct i;try reflexivity;cbn [qword_at];
 repeat match goal with |-context[match ?x with _=>_ end]=>is_var x;destruct x end;
 rewrite ?reg_number_gn;reflexivity.
Qed.
Lemma qword_dest next s i out : qword_op next s i=Some out ->
 exists v,out=vector_dest s (Instructions.destination i) v.
Proof.
 rewrite qword_op_at;qword_forms i;try destruct (_=?0);intro R;try discriminate;
 injection R as <-;eexists;reflexivity.
Qed.
Lemma qword_state next s i out : qword_op next s i=Some out ->
 mem out=mem s /\ regs out=regs s /\ flag out=flag s.
Proof. intro R;destruct (qword_dest _ _ _ _ R) as [v ->];repeat split. Qed.

(* The interpreter, with the general registers numbered by [g]. An
   instruction outside these forms has no step. *)
Definition interpret_at (g : State.gpr -> nat) origin off n (i : Instr.instr) s carry
 : option (state*list store) :=
 let next:=off+Z.of_nat n in
 let ip:=word (origin+off) in
 let go s c := Some (State (Running next) s c,[]) in
 let cmp a b:=go (with_zf s (a=?b)) (Some (a<?b)) in
 let write w:=Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w]) in
 let at_ (a : Instr.addr) (f : Z -> option (state*list store)) := match a with
   | Instr.Mem b ix d => f (effective s (g b) (scaled_index g ix) (disp_x1 d))
   | Instr.RipRel _ => None end in
 let loads := go (IndexedLoads.execute [i] s) carry in
 match i with
 | Instr.MOVrr Instr.W64 d r => go (set s (g d) (regs s (g r))) carry
 | Instr.MOVrr Instr.W32 d r => go (set s (g d) (regs s (g r) mod 2^32)) carry
 | Instr.MOVrm Instr.W64 d a => at_ a (fun x=>go (set s (g d) (read_word (mem s) x)) carry)
 | Instr.MOVrm Instr.W32 d a => at_ a (fun x=>go (set s (g d) (read_le 4 (mem s) x)) carry)
 | Instr.MOVmr Instr.W64 a r => at_ a (fun x=>write (qword ip x (regs s (g r))))
 | Instr.MOVrm8 d a => at_ a (fun x=>go (low_byte s (g d) (mem s x)) carry)
 | Instr.MOVmr8 a r =>
   let other:=at_ a (fun x=>write (Store ip x 1 (fun _=>regs s (g r) mod 256))) in
   match a with
   | Instr.Mem b (Some (ix, Instr.S1)) Instr.NoDisp => write (byte_store ip (g r) (g b) (g ix) s)
   | _ => other
   end
 | Instr.MOVri32 d k => go (set s (g d) (k mod 2^32)) carry
 | Instr.MOVri64 d k => go (set s (g d) (word k)) carry
 | Instr.MOVmsi a k => at_ a (fun x=>write (qword ip x k))
 | Instr.MOVZXrr8 d r => go (set s (g d) (regs s (g r) mod 256)) carry
 | Instr.MOVZXrm false d a => at_ a (fun x=>go (set s (g d) (mem s x mod 256)) carry)
 | Instr.LEA d a => at_ a (fun x=>go (set s (g d) x) carry)
 | Instr.ALUrr Instr.Cmp Instr.W64 l r => cmp (word (regs s (g l))) (word (regs s (g r)))
 | Instr.ALUrr Instr.Xor Instr.W32 d r =>
   if same_reg d r then go (with_zf (set s (g d) 0) true) (Some false) else None
 | Instr.ALUrr Instr.And Instr.W32 d r => let v:=Z.land (regs s (g d)) (regs s (g r)) mod 2^32 in
   go (with_zf (set s (g d) v) (v=?0)) (Some false)
 | Instr.ALUrr Instr.Or Instr.W32 d r => let v:=Z.lor (regs s (g d)) (regs s (g r)) mod 2^32 in
   go (with_zf (set s (g d) v) (v=?0)) (Some false)
 | Instr.ALUrr8 Instr.And d r => let v:=Z.land (regs s (g d) mod 256) (regs s (g r) mod 256) in
   go (with_zf (low_byte s (g d) v) (v=?0)) (Some false)
 | Instr.ALUri Instr.Cmp Instr.W64 r k Instr.Imm8 => cmp (word (regs s (g r))) (unsigned64 k)
 | Instr.ALUri Instr.Cmp Instr.W32 r k _ => cmp (regs s (g r) mod 2^32) (k mod 2^32)
 | Instr.ALUri Instr.Sub Instr.W64 r k _ =>
   let a:=word (regs s (g r)) in let b:=word k in let v:=word (a-b) in
   go (with_zf (set s (g r) v) (v=?0)) (Some (a<?b))
 | Instr.ALUri Instr.Add Instr.W64 r k _ => let sum:=word (regs s (g r))+word k in let v:=word sum in
   go (with_zf (set s (g r) v) (v=?0)) (Some (2^64<=?sum))
 | Instr.ALUri Instr.Add Instr.W32 r k _ =>
   let m:=2^32 in let a:=regs s (g r) mod m+k mod m in let v:=a mod m in
   go (with_zf (set s (g r) v) (v=?0)) (Some (m<=?a))
 | Instr.ALUri Instr.And Instr.W64 r k _ => let v:=word (Z.land (regs s (g r)) k) in
   go (with_zf (set s (g r) v) (v=?0)) (Some false)
 | Instr.ALUmi Instr.Cmp Instr.W64 a k _ => at_ a (fun x=>cmp (read_word (mem s) x) (word k))
 | Instr.TESTrr Instr.W64 a b =>
   if same_reg a b then go (with_zf s (word(regs s (g a))=?0)) (Some false) else None
 | Instr.TESTrr Instr.W32 a b =>
   if same_reg a b then go (with_zf s (regs s (g a) mod 2^32=?0)) (Some false) else None
 | Instr.INC Instr.W64 r => let t:=word(regs s (g r)+1) in go (with_zf (set s (g r) t) (t=?0)) carry
 | Instr.INC Instr.W32 r => let v:=(regs s (g r)+1) mod 2^32 in go (with_zf (set s (g r) v) (v=?0)) carry
 | Instr.DEC Instr.W32 r => let v:=(regs s (g r)-1) mod 2^32 in go (with_zf (set s (g r) v) (v=?0)) carry
 | Instr.NOT Instr.W32 r => go (set s (g r) (Z.lnot (regs s (g r)) mod 2^32)) carry
 | Instr.SHIFT true Instr.W32 r k => let n:=k mod 32 in let a:=regs s (g r) mod 2^32 in
   let v:=Z.shiftl a n mod 2^32 in
   if n=?0 then go (set s (g r) v) carry
   else go (with_zf (set s (g r) v) (v=?0)) (Some(Z.testbit a (32-n)))
 | Instr.SHIFT false Instr.W32 r k => let n:=k mod 32 in let a:=regs s (g r) mod 2^32 in
   let v:=Z.shiftr a n mod 2^32 in
   if n=?0 then go (set s (g r) v) carry
   else go (with_zf (set s (g r) v) (v=?0)) (Some(Z.testbit a (n-1)))
 | Instr.SHR1 Instr.W32 State.RAX => let v:=regs s 0%nat mod 2^32 in let t:=v/2 in
   go (with_zf (set s 0 t) (t=?0)) (Some (Z.odd v))
 | Instr.CMOV Instr.CondB Instr.W64 d r => option_map (fun b:bool=>(State (Running next)
     (if b then set s (g d) (regs s (g r)) else s) carry,[])) carry
 | Instr.SETCC Instr.CondNE d =>
   option_map (fun z=>(State(Running next) (low_byte s (g d) (Z.b2z(negb z))) carry,[])) (flag s)
 | Instr.PUSH r => Some (State (Running next) (push s (regs s (g r))) carry,
                         [qword ip (word (regs s 4%nat-8)) (regs s (g r))])
 | Instr.POP r => go (pop s (g r)) carry
 | Instr.CALL d =>
   let target:=next+d in
   Some (State (Running (word (origin+target)-origin)) (push s (origin+next)) carry,
         [qword ip (word (regs s 4%nat-8)) (origin+next)])
 | Instr.RET => Some (State (Returned (word (stack_top (regs s) (mem s)))) (returning s) carry,[])
 | Instr.JMP _ d => Some (State (Running (next+d)) s carry,[])
 | Instr.JCC cc _ d => option_map (fun take:bool=>(State (Running (if take then next+d else next)) s carry,[]))
     (eval_condition cc (flag s) carry)
 | Instr.VPBROADCASTQr d r =>
   go (CPU (regs s) (fun j=>put (vectors s j) d (regs s (g r))) (flag s) (mem s)) carry
 | Instr.VPBROADCASTQm r (Instr.RipRel d) => let v:=read_word (mem s) (word (origin+next+d)) in
   go (CPU (regs s) (fun j=>put (vectors s j) r v) (flag s) (mem s)) carry
 (* Vector loads and permutations evaluated by the indexed-load summary. *)
 | Instr.VBIN (Instr.VPUNPCKLQDQ | Instr.VPUNPCKHQDQ) _ O false _ (Instr.VReg _)
 | Instr.VSHUFI64X2 _ _ _ _ | Instr.VINSERTI64X4 _ _ (Instr.Mem _ None _) _
 | Instr.VMOV false _ O false (Instr.VMem (Instr.Mem _ None _)) => loads
 (* Two forms execute VMOVDQU ymm. Loads through RSI or RDI without a
    displacement read the address as the scalar forms do, as the routes of
    the component proofs expect. *)
 | Instr.VMOVDQUy r (Instr.Mem b None dd) =>
   match dd with
   | Instr.NoDisp => if source_index b then
       let base:=effective s (g b) None 0 in
       let lanes:=fun j=>if (j<?4)%nat then read_word (mem s) (base+8*Z.of_nat j) else 0 in
       go (CPU (regs s) (fun j=>put (vectors s j) r (lanes j)) (flag s) (mem s)) carry
     else loads
   | _ => loads
   end
 | Instr.VMOVstore false (Instr.Mem b None dd) O r =>
   write (vector ip (word (regs s (g b)+disp_x64 dd)) (fun j=>vectors s j r))
 | Instr.VEXTRACTI64X4 (Instr.Mem b None dd) r k =>
   let v:=fun j=>vectors s (if is_one k then (4+j)%nat else j) r in
   write (Store ip (word(regs s (g b)+disp_x32 dd)) 32 (vector_byte v))
 | Instr.VMOVQstore (Instr.Mem b None dd) r =>
   write (qword ip (word(regs s (g b)+disp_x1 dd)) (vectors s 0%nat r))
 (* Aligned 64-byte rows. *)
 | Instr.VMOV true r O false (Instr.VMem (Instr.Mem b None dd)) =>
   let addr:=word(regs s (g b)+disp_x64 dd) in
   if addr mod 64=?0 then go (vector_dest s r (fun j=>vector_load s j (g b) (disp_x64 dd))) carry else None
 | Instr.VMOVstore true (Instr.Mem b None dd) O r =>
   let addr:=word(regs s (g b)+disp_x64 dd) in
   if addr mod 64=?0 then write (vector ip addr (fun j=>vectors s j r)) else None
 | Instr.VZEROUPPER =>
   go (CPU (regs s) (fun j r=>Bits.vzeroupper_lane r j 0 (vectors s j r)) (flag s) (mem s)) carry
 | Instr.VMOVDQy_store true a r => at_ a (fun dst=>
   if dst mod 32=?0 then write (Store ip dst 32 (vector_byte (fun j=>vectors s j r))) else None)
 | Instr.VMOVDQy_store false a r => at_ a (fun x=>write (Store ip x 32 (vector_byte (fun j=>vectors s j r))))
 | Instr.VBIN _ _ _ _ _ _ | Instr.VSHIFT _ _ _ _ | Instr.VMOV _ _ _ _ _ =>
   option_map (fun v=>(State (Running next) v carry,[])) (qword_op (origin+next) s i)
 | _ => None
 end.

Definition interpret := interpret_at gn.
(* Split an instruction until [interpret_at], reduced by [tac], is a result. *)
Ltac forms_with tac i := destruct i;tac;
 repeat match goal with |-context[match ?x with _=>_ end]=>is_var x;destruct x;tac end.
Ltac forms i := unfold interpret;forms_with ltac:(cbn [interpret_at]) i.

(* [step] is the interpreter with the operand functions unfolded: on a
   closed instruction it reduces to the state update without naming them.
   A reduction copies this term once for each step it takes, so the seven
   definitions that precede the match are unfolded here and the register
   numbering is an argument, which leaves one substitution. *)
Definition step := ltac:(
 let rec inline k t := lazymatch k with
   | O => t
   | S ?k => lazymatch t with (let x := ?v in @?f x) => let u := eval cbv beta in (f v) in inline k u end
   end in
 let form := constr:(fun (g : State.gpr -> nat) (origin off : Z) (n : nat) (i : Instr.instr) (s : cpu)
     (carry : option bool) =>
   ltac:(let t := eval cbv beta delta [interpret_at scaled_index Instr.scale_factor disp_x1 disp_x32
           disp_x64 same_reg is_one unsigned64 source_index] in (interpret_at g origin off n i s carry) in
         let u := inline 7%nat t in exact u)) in
 let number := eval cbv delta [reg_number] in reg_number in
 exact (form number)).
Lemma step_interpret o off n i s c : step o off n i s c=interpret o off n i s c.
Proof.
 change (interpret_at reg_number o off n i s c=interpret_at gn o off n i s c).
 forms_with ltac:(cbn [interpret_at]) i;rewrite ?scaled_index_gn,?reg_number_gn;reflexivity.
Qed.

(* The step of each memory form of [VectorMoves] and [QwordRegister], in
   its own arguments. The other forms step by computation. *)
Section Forms.
Variables (o off : Z) (n : nat) (s : cpu) (c : option bool).
Local Notation next := (off+Z.of_nat n).
Local Notation ip := (word (o+off)).
Local Ltac operands B := rewrite step_interpret;unfold interpret,VectorMoves.core_mem;cbn [interpret_at];
 rewrite ?qword_op_at;cbn [qword_at option_map];
 rewrite ?(num_gpr_nat _ B : gn (gpr_nat _)=_),?disp_x64_value,?disp_x32_value,?disp_x1_value,
   ?Basics.disp_value_for by lia.
Lemma step_Output src b d : (b<16)%nat -> step o off n (VectorMoves.Output src b d) s c=
 let w:=vector ip (word (regs s b+d)) (fun j=>vectors s j src) in
 Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) c,[w]).
Proof. intro B;unfold VectorMoves.Output;now operands B. Qed.
Lemma step_Extract src b d high : (b<16)%nat -> step o off n (VectorMoves.Extract src b d high) s c=
 let w:=Store ip (word (regs s b+d)) 32 (vector_byte (fun j=>vectors s (if high then (4+j)%nat else j) src)) in
 Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) c,[w]).
Proof. intro B;unfold VectorMoves.Extract;destruct high;now operands B. Qed.
Lemma step_LowWord src b d : (b<16)%nat -> step o off n (VectorMoves.LowWord src b d) s c=
 let w:=qword ip (word (regs s b+d)) (vectors s 0%nat src) in
 Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) c,[w]).
Proof. intro B;unfold VectorMoves.LowWord;now operands B. Qed.
Lemma step_Row writing r b d : (b<16)%nat -> step o off n (VectorMoves.Row writing r b d) s c=
 let addr:=word (regs s b+d) in
 if addr mod 64=?0 then
   if writing then let w:=vector ip addr (fun j=>vectors s j r) in
     Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) c,[w])
   else Some (State (Running next) (vector_dest s r (fun j=>vector_load s j b d)) c,[])
 else None.
Proof. intro B;unfold VectorMoves.Row;destruct writing;now operands B. Qed.
Lemma step_MemoryArithmetic sub d a b disp : (b<16)%nat ->
 step o off n (QwordRegister.MemoryArithmetic sub d a b disp) s c=
 Some (State (Running next) (vector_dest s d (fun j=>(if sub then Bits.vpsubq else Bits.vpaddq)
   (vectors s j a) (vector_load s j b disp))) c,[]).
Proof. intro B;unfold QwordRegister.MemoryArithmetic;destruct sub;now operands B. Qed.
End Forms.

(* The forms [interpret] steps. *)
Definition supported (i : Instr.instr) : bool :=
 match i with
 | Instr.MOVrr _ _ _ | Instr.MOVri32 _ _ | Instr.MOVri64 _ _ | Instr.MOVZXrr8 _ _
 | Instr.ALUrr Instr.Cmp Instr.W64 _ _ | Instr.ALUrr (Instr.And | Instr.Or) Instr.W32 _ _
 | Instr.ALUrr8 Instr.And _ _ | Instr.ALUri Instr.Cmp Instr.W64 _ _ Instr.Imm8
 | Instr.ALUri Instr.Cmp Instr.W32 _ _ _ | Instr.ALUri (Instr.Sub | Instr.And) Instr.W64 _ _ _
 | Instr.ALUri Instr.Add _ _ _ _ | Instr.INC _ _ | Instr.DEC Instr.W32 _ | Instr.NOT Instr.W32 _
 | Instr.SHIFT _ Instr.W32 _ _ | Instr.SHR1 Instr.W32 State.RAX | Instr.CMOV Instr.CondB Instr.W64 _ _
 | Instr.SETCC Instr.CondNE _ | Instr.PUSH _ | Instr.POP _ | Instr.CALL _ | Instr.RET | Instr.JMP _ _
 | Instr.JCC _ _ _ | Instr.VPBROADCASTQr _ _ | Instr.VPBROADCASTQm _ (Instr.RipRel _)
 | Instr.VSHUFI64X2 _ _ _ _ | Instr.VINSERTI64X4 _ _ (Instr.Mem _ None _) _
 | Instr.VMOVDQUy _ (Instr.Mem _ None _) | Instr.VMOVstore _ (Instr.Mem _ None _) O _
 | Instr.VEXTRACTI64X4 (Instr.Mem _ None _) _ _ | Instr.VMOVQstore (Instr.Mem _ None _) _
 | Instr.VZEROUPPER | Instr.VSHIFT _ _ _ _
 | Instr.MOVrm _ _ (Instr.Mem _ _ _) | Instr.MOVmr Instr.W64 (Instr.Mem _ _ _) _
 | Instr.MOVrm8 _ (Instr.Mem _ _ _) | Instr.MOVmr8 (Instr.Mem _ _ _) _ | Instr.MOVmsi (Instr.Mem _ _ _) _
 | Instr.MOVZXrm false _ (Instr.Mem _ _ _) | Instr.LEA _ (Instr.Mem _ _ _)
 | Instr.ALUmi Instr.Cmp Instr.W64 (Instr.Mem _ _ _) _ _ | Instr.VMOVDQy_store _ (Instr.Mem _ _ _) _
 | Instr.VBIN (Instr.VPADDQ | Instr.VPSUBQ) _ O false _ (Instr.VMem (Instr.Mem _ None _))
 | Instr.VBIN Instr.VPSUBQ _ O false _ (Instr.VBcst (Instr.RipRel _))
 | Instr.VMOV true _ O false (Instr.VReg _ | Instr.VMem (Instr.RipRel _))
 | Instr.VMOV _ _ O false (Instr.VMem (Instr.Mem _ None _)) => true
 | Instr.ALUrr Instr.Xor Instr.W32 a b | Instr.TESTrr _ a b => same_reg a b
 | Instr.VBIN op _ O false _ (Instr.VReg _) => match op with Instr.VPMINUQ => false | _ => true end
 | _ => false
 end.
Lemma step_supported o off n i s c r : step o off n i s c=Some r -> supported i=true.
Proof.
 rewrite step_interpret;unfold interpret;forms_with ltac:(cbn [interpret_at supported]) i;try discriminate;try reflexivity;
 try (destruct (same_reg _ _);(discriminate || reflexivity));
 match goal with |-context[qword_op ?a ?b ?k]=>destruct (qword_op a b k) eqn:Q;[|discriminate];
   revert Q;rewrite qword_op_at;cbn [qword_at];discriminate end.
Qed.

(* The register forms [qword_op] evaluates lane by lane through [bits]. *)
Definition lanewise (i : Instr.instr) : bool :=
 match i with
 | Instr.VBIN (Instr.VPADDQ | Instr.VPSUBQ | Instr.VPMULLQ | Instr.VPXORQ | Instr.VPANDQ
              | Instr.VPMADD52LUQ | Instr.VPMADD52HUQ) _ O false _ (Instr.VReg _)
 | Instr.VSHIFT _ _ _ _ | Instr.VMOV true _ O false (Instr.VReg _) => true
 | _ => false
 end.
Lemma step_lanewise o off n i s c : lanewise i=true ->
 step o off n i s c=Some (State (Running (off+Z.of_nat n))
   (vector_dest s (Instructions.destination i) (fun j=>bits (vector_load s j) (vectors s j) i)) c,[]).
Proof.
 rewrite step_interpret;unfold interpret;forms_with ltac:(cbn [interpret_at lanewise]) i;
 try discriminate;intros _;rewrite qword_op_at;reflexivity.
Qed.

(* The loads and permutations evaluated through the indexed-load summary. *)
Definition summarized (i : Instr.instr) : bool :=
 match i with
 | Instr.VBIN (Instr.VPUNPCKLQDQ | Instr.VPUNPCKHQDQ) _ O false _ (Instr.VReg _)
 | Instr.VSHUFI64X2 _ _ _ _ | Instr.VINSERTI64X4 _ _ (Instr.Mem _ None _) _
 | Instr.VMOV false _ O false (Instr.VMem (Instr.Mem _ None _)) => true
 | Instr.VMOVDQUy _ (Instr.Mem b None dd) =>
   match dd with Instr.NoDisp => negb (source_index b) | _ => true end
 | _ => false
 end.
Lemma step_summarized o off n i s c : summarized i=true ->
 step o off n i s c=Some (State (Running (off+Z.of_nat n)) (IndexedLoads.execute [i] s) c,[]).
Proof.
 rewrite step_interpret;unfold interpret;forms_with ltac:(cbn [interpret_at summarized]) i;
 try discriminate;try reflexivity;intro K;apply negb_true_iff in K;now rewrite K.
Qed.

Definition fetch origin text st := match loc st with Returned _=>None | Running off=>
 if off<?0 then None else
 match decode (skipn (Z.to_nat off) text) with Some (n,op)=>step origin off n op (cpu_state st) (cf st)
 | None=>None end end.

Lemma fetch_at o text off s c n op : 0<=off ->
 decode (skipn (Z.to_nat off) text)=Some (n,op) ->
 fetch o text (State (Running off) s c)=step o off n op s c.
Proof. intros O D;unfold fetch;cbn [loc cpu_state cf]. rewrite (proj2 (Z.ltb_ge _ _) O). now rewrite D. Qed.


Definition steps origin text := Trace.steps (fetch origin text).
Lemma step_memory o off n op s c t ws : step o off n op s c=Some(t,ws) ->
 mem (cpu_state t)=WriteTrace.replay (mem s) ws.
Proof.
 rewrite step_interpret;forms op;try discriminate;
 try match goal with
 | |-context[option_map _ (qword_op ?a ?b ?i)]=>
   let V:=fresh in destruct (qword_op a b i) eqn:V;[apply qword_state in V|]
 | |-context[option_map _ ?x]=>destruct x as [[]|]
 | |-context[if ?b then _ else _]=>destruct b end;
 cbn [option_map];intro E;try discriminate;injection E as <- <-;try reflexivity;
 match goal with V:_ /\ _ |- _=>exact (proj1 V) end.
Qed.
Theorem steps_memory o text s ws t : steps o text s ws t ->
 mem (cpu_state t)=WriteTrace.replay (mem (cpu_state s)) ws.
Proof.
 induction 1 as [|s mid last ws tail F R IH];[reflexivity|].
 unfold fetch in F;destruct (loc s);try discriminate. destruct (_<?_);try discriminate.
 destruct (decode _) as [[n op]|];try discriminate. rewrite replay_app,<-(step_memory _ _ _ _ _ _ _ _ F);exact IH.
Qed.

Definition observe fuel origin text := Trace.observe fuel (fetch origin text).
Lemma observe_steps fuel origin text st :
 let '(t,ws):=observe fuel origin text st in steps origin text st ws t.
Proof. apply Trace.observe_steps. Qed.
