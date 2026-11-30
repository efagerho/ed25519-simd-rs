From Machine.sym Require Trace.
From Machine.core Require Bits.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.LinkedCalls sym.cursors.StoreInstructions
 sym.cursors.WordSemantics sym.regions.ByteMemory sym.regions.FlatMemory core.theory.WriteTrace.
From Machine Require sym.assembly.QwordRegister sym.assembly.VectorMoves sym.packing.IndexedLoads.
From Machine.core Require State Instr Decode Step.
Import ListNotations. Local Open Scope Z_scope.

(* Scalar and vector-move forms used by scatter and the batch wrapper.
   The PC is a byte offset in the linked text. RET yields an absolute IP. *)
Inductive addr := Address (base:nat) (index:option (nat*Z)) (disp:Z).
Notation condition := Instr.cond (only parsing).
Notation Equal := Instr.CondE (only parsing).
Notation Unequal := Instr.CondNE (only parsing).
Notation Below := Instr.CondB (only parsing).
Notation AtLeast := Instr.CondAE (only parsing).
Notation Above := Instr.CondA (only parsing).
Inductive instruction :=
| Load64 (r:nat) (a:addr) | Load8 (r:nat) (a:addr) | Store8 (i:indexed_byte)
| CompareImm (r:nat) (k:Z) | Compare (l r:nat) | Test (r:nat)
| Zero32 (r:nat) | And8 (d r:nat) | ShrEax | Inc (r:nat)
| RestoreG (r:nat) | Imm32 (r:nat) (imm:Z) | Test32 (r:nat)
| BroadcastG (dst src:nat)
| SaveG (r:nat) | CopyG (dst src:nat) | LeaG (dst:nat) (a:addr)
| Sub64 (r:nat) (k:Z) | Add32 (r:nat) (k:Z) | Compare32 (r:nat) (k:Z)
| MoveBelow (dst src:nat) | Store64 (r:nat) (a:addr)
| Copy32 (dst src:nat) | StoreAlignedY (r:nat) (a:addr)
| LoadY (r:nat) (a:addr) | StoreY (r:nat) (a:addr)
| VectorMove (op:VectorMoves.operation) | Add64 (r:nat) (k:Z) | CallRelative (disp:Z)
| StoreImmediate (a:addr) (k:Z) | Jump (disp:Z)
| Branch (c:condition) (disp:Z) | Ret
| QwordOp (i:QwordRegister.op)
| AndImmediate (r:nat) (mask:Z) | BroadcastRip (r:nat) (disp:Z)
| AlignedRow (i:VectorMoves.aligned_row)
| Shl32 (r:nat) (imm:Z) | Or32 (dst src:nat) | ZeroUpper
| Shr32 (r:nat) (imm:Z) | And32 (dst src:nat) | ExtendByte (dst src:nat) | StoreByte (r:nat) (a:addr) | Dec32 (r:nat) | Inc32 (r:nat)
| CompareMemImm (a:addr) (imm:Z) | SetNotEqual (d:nat) | LoadZX8 (d:nat) (a:addr) | Not32 (r:nat) | Imm64 (r:nat) (imm:Z) | Load32 (r:nat) (a:addr).

(* Instructions are read by the core decoder. [lower] names the form this
   interpreter executes for a core instruction, if it has one. *)
Definition gn (r : State.gpr) : nat := Z.to_nat (State.gpr_num r).
Definition laddr (n : Z) (a : Instr.addr) : option addr :=
  match a with
  | Instr.Mem b index d =>
      Some (Address (gn b)
              (match index with Some (i, sc) => Some (gn i, Instr.scale_factor sc) | None => None end)
              (Step.disp_value n d))
  | Instr.RipRel _ => None
  end.
Definition lower (i : Instr.instr) : option instruction :=
  let n := Instr.tuple i in
  let at_ (a : Instr.addr) (f : addr -> instruction) := option_map f (laddr n a) in
  let alu (d : nat) (op : opcode) := Some (QwordOp (QwordRegister.Alu (d, op))) in
  match i with
  | Instr.MOVrr Instr.W64 d s => Some (CopyG (gn d) (gn s))
  | Instr.MOVrr Instr.W32 d s => Some (Copy32 (gn d) (gn s))
  | Instr.MOVrm Instr.W64 d a => at_ a (Load64 (gn d))
  | Instr.MOVrm Instr.W32 d a => at_ a (Load32 (gn d))
  | Instr.MOVmr Instr.W64 a s => at_ a (Store64 (gn s))
  | Instr.MOVrm8 d a => at_ a (Load8 (gn d))
  | Instr.MOVmr8 a s =>
      match a with
      | Instr.Mem b (Some (ix, Instr.S1)) Instr.NoDisp => Some (Store8 (IndexedByte (gn s) (gn b) (gn ix)))
      | _ => at_ a (StoreByte (gn s))
      end
  | Instr.MOVri32 d imm => Some (Imm32 (gn d) imm)
  | Instr.MOVri64 d imm => Some (Imm64 (gn d) imm)
  | Instr.MOVmsi a imm => at_ a (fun x => StoreImmediate x imm)
  | Instr.MOVZXrr8 d s => Some (ExtendByte (gn d) (gn s))
  | Instr.MOVZXrm false d a => at_ a (LoadZX8 (gn d))
  | Instr.LEA d a => at_ a (LeaG (gn d))
  | Instr.ALUrr Instr.Cmp Instr.W64 d s => Some (Compare (gn d) (gn s))
  | Instr.ALUrr Instr.Xor Instr.W32 d s => if State.gpr_eqb d s then Some (Zero32 (gn d)) else None
  | Instr.ALUrr Instr.And Instr.W32 d s => Some (And32 (gn d) (gn s))
  | Instr.ALUrr Instr.Or Instr.W32 d s => Some (Or32 (gn d) (gn s))
  | Instr.ALUrr8 Instr.And d s => Some (And8 (gn d) (gn s))
  | Instr.ALUri Instr.Cmp Instr.W64 d imm Instr.Imm8 => Some (CompareImm (gn d) (word imm))
  | Instr.ALUri Instr.Cmp Instr.W32 d imm _ => Some (Compare32 (gn d) imm)
  | Instr.ALUri Instr.Sub Instr.W64 d imm _ => Some (Sub64 (gn d) imm)
  | Instr.ALUri Instr.Add Instr.W64 d imm _ => Some (Add64 (gn d) imm)
  | Instr.ALUri Instr.Add Instr.W32 d imm _ => Some (Add32 (gn d) imm)
  | Instr.ALUri Instr.And Instr.W64 d imm _ => Some (AndImmediate (gn d) imm)
  | Instr.ALUmi Instr.Cmp Instr.W64 a imm _ => at_ a (fun x => CompareMemImm x imm)
  | Instr.TESTrr Instr.W64 a b => if State.gpr_eqb a b then Some (Test (gn a)) else None
  | Instr.TESTrr Instr.W32 a b => if State.gpr_eqb a b then Some (Test32 (gn a)) else None
  | Instr.INC Instr.W64 r => Some (Inc (gn r))
  | Instr.INC Instr.W32 r => Some (Inc32 (gn r))
  | Instr.DEC Instr.W32 r => Some (Dec32 (gn r))
  | Instr.NOT Instr.W32 r => Some (Not32 (gn r))
  | Instr.SHIFT true Instr.W32 r count => Some (Shl32 (gn r) count)
  | Instr.SHIFT false Instr.W32 r count => Some (Shr32 (gn r) count)
  | Instr.SHR1 Instr.W32 State.RAX => Some ShrEax
  | Instr.CMOV Instr.CondB Instr.W64 d s => Some (MoveBelow (gn d) (gn s))
  | Instr.SETCC Instr.CondNE d => Some (SetNotEqual (gn d))
  | Instr.PUSH r => Some (SaveG (gn r))
  | Instr.POP r => Some (RestoreG (gn r))
  | Instr.CALL rel => Some (CallRelative rel)
  | Instr.RET => Some Ret
  | Instr.JMP _ rel => Some (Jump rel)
  | Instr.JCC c _ rel => Some (Branch c rel)
  | Instr.VPBROADCASTQr d s => Some (BroadcastG d (gn s))
  | Instr.VPBROADCASTQm d (Instr.RipRel rel) => Some (BroadcastRip d rel)
  | Instr.VBIN op d O false a (Instr.VReg r) =>
      match op with
      | Instr.VPADDQ => alu d (Instructions.Add a r) | Instr.VPSUBQ => alu d (Instructions.Sub a r)
      | Instr.VPMULLQ => alu d (Instructions.Mul a r) | Instr.VPXORQ => alu d (Instructions.Xor a r)
      | Instr.VPANDQ => alu d (Instructions.And a r)
      | Instr.VPMADD52LUQ => alu d (Instructions.Madd false a r)
      | Instr.VPMADD52HUQ => alu d (Instructions.Madd true a r)
      | Instr.VPORQ => Some (QwordOp (QwordRegister.Or d a r))
      | Instr.VPERMT2Q => Some (QwordOp (QwordRegister.Permute2 d a r))
      | Instr.VPUNPCKLQDQ => Some (VectorMove (VectorMoves.Input (IndexedLoad.UnpackWords false d a r)))
      | Instr.VPUNPCKHQDQ => Some (VectorMove (VectorMoves.Input (IndexedLoad.UnpackWords true d a r)))
      | Instr.VPMINUQ => None
      end
  | Instr.VBIN Instr.VPADDQ d O false a (Instr.VMem (Instr.Mem b None dd)) =>
      Some (QwordOp (QwordRegister.MemoryArithmetic false d a (gn b) (Step.disp_value 64 dd)))
  | Instr.VBIN Instr.VPSUBQ d O false a (Instr.VMem (Instr.Mem b None dd)) =>
      Some (QwordOp (QwordRegister.MemoryArithmetic true d a (gn b) (Step.disp_value 64 dd)))
  | Instr.VBIN Instr.VPSUBQ d O false a (Instr.VBcst (Instr.RipRel rel)) =>
      Some (QwordOp (QwordRegister.SubRip d a rel))
  | Instr.VSHIFT lft d s count =>
      alu d (if lft then Instructions.Shl s (Z.to_nat count) else Instructions.Shr s (Z.to_nat count))
  | Instr.VSHUFI64X2 d a b imm =>
      Some (VectorMove (VectorMoves.Input (IndexedLoad.ShuffleWords d a b (Z.to_nat imm))))
  | Instr.VINSERTI64X4 d r (Instr.Mem b None dd) imm =>
      Some (VectorMove (VectorMoves.Input
        (IndexedLoad.InsertY d r (IndexedLoad.Addr (gn b) false (Step.disp_value 32 dd)) (imm =? 1))))
  | Instr.VEXTRACTI64X4 (Instr.Mem b None dd) s imm =>
      Some (VectorMove (VectorMoves.Extract s (gn b) (Step.disp_value 32 dd) (imm =? 1)))
  | Instr.VMOV true d O false (Instr.VReg b) => alu d (Instructions.Copy b)
  | Instr.VMOV true d O false (Instr.VMem (Instr.RipRel rel)) => Some (QwordOp (QwordRegister.AlignedRip d rel))
  | Instr.VMOV true d O false (Instr.VMem (Instr.Mem b None dd)) =>
      Some (AlignedRow (VectorMoves.Row false d (gn b) (Step.disp_value 64 dd)))
  | Instr.VMOV false d O false (Instr.VMem (Instr.Mem b None dd)) =>
      Some (VectorMove (VectorMoves.Input
        (IndexedLoad.LoadZ d (IndexedLoad.Addr (gn b) false (Step.disp_value 64 dd)))))
  | Instr.VMOVstore true (Instr.Mem b None dd) O s =>
      Some (AlignedRow (VectorMoves.Row true s (gn b) (Step.disp_value 64 dd)))
  | Instr.VMOVstore false (Instr.Mem b None dd) O s =>
      Some (VectorMove (VectorMoves.Output s (gn b) (Step.disp_value 64 dd)))
  | Instr.VZEROUPPER => Some ZeroUpper
  (* Two forms execute VMOVDQU ymm. Loads through RSI or RDI without a
     displacement use the scalar form, the others the vector-move form, as
     the routes of the component proofs expect. *)
  | Instr.VMOVDQUy d (Instr.Mem b None Instr.NoDisp) =>
      match b with
      | State.RSI | State.RDI => Some (LoadY d (Address (gn b) None 0))
      | _ => Some (VectorMove (VectorMoves.Input (IndexedLoad.LoadY d (IndexedLoad.Addr (gn b) false 0))))
      end
  | Instr.VMOVDQUy d (Instr.Mem b None dd) =>
      Some (VectorMove (VectorMoves.Input
        (IndexedLoad.LoadY d (IndexedLoad.Addr (gn b) false (Step.disp_value 1 dd)))))
  | Instr.VMOVDQy_store true a s => at_ a (StoreAlignedY s)
  | Instr.VMOVDQy_store false a s => at_ a (StoreY s)
  | Instr.VMOVQstore (Instr.Mem b None dd) s =>
      Some (VectorMove (VectorMoves.LowWord s (gn b) (Step.disp_value 1 dd)))
  | _ => None
  end.

(* The core decoder sees the same fifteen bytes it fetches at run time. *)
Definition decode (bs : list Z) : option (nat * instruction) :=
  match Decode.decode (firstn 15 bs) with
  | Some (n, i) => option_map (fun op => (n, op)) (lower i)
  | None => None
  end.

Definition effective s a := match a with Address b ix d=>word (regs s b+
 (match ix with Some (i,k)=>regs s i*k | None=>0 end)+d) end.
Definition low_byte s d v := set s d (regs s d-regs s d mod 256+v mod 256).
Definition with_zf s z := CPU (regs s) (vectors s) (Some z) (mem s).
Inductive location := Running (off:Z) | Returned (ip:Z).
Record state := State { loc:location; cpu_state:cpu; cf:option bool }.
Notation eval_condition := Step.condition_flags (only parsing).
Definition vector_dest s r (v:nat->Z) := CPU (regs s) (fun j=>put (vectors s j) r (v j)) (flag s) (mem s).
Definition vector_load s j b d := read_word (mem s) (word(regs s b+d)+8*Z.of_nat j).
Definition qword_op next s i := match i with
 | QwordRegister.Alu (d,op)=>Some(vector_dest s d (fun j=>bits (vector_load s j) (vectors s j) d op))
 | QwordRegister.Or d a b=>Some(vector_dest s d (fun j=>word(Z.lor (vectors s j a) (vectors s j b))))
 | QwordRegister.Permute2 d idx b=>Some(vector_dest s d (fun j=>
     let k:=vectors s j idx mod 16 in vectors s (Z.to_nat(k mod 8)) (if k<?8 then d else b)))
 | QwordRegister.AlignedRip d disp=>let addr:=word(next+disp) in
   if addr mod 64=?0 then Some(vector_dest s d (fun j=>read_word (mem s) (addr+8*Z.of_nat j))) else None
 | QwordRegister.SubRip d a disp=>let v:=read_word (mem s) (word(next+disp)) in
   Some(vector_dest s d (fun j=>Bits.vpsubq (vectors s j a) v))
 | QwordRegister.MemoryArithmetic sub d a b disp=>
   Some(vector_dest s d (fun j=>(if sub then Bits.vpsubq else Bits.vpaddq)
       (vectors s j a) (vector_load s j b disp))) end.

Lemma qword_state next s i out : qword_op next s i=Some out ->
 mem out=mem s /\ regs out=regs s /\ flag out=flag s.
Proof.
 destruct i as [[d op]| | | | |];cbn [qword_op];try destruct (_=?0);intro R;try discriminate;
 injection R as <-;repeat split;reflexivity.
Qed.

Definition step origin off n op s carry : option (state*list store) :=
 let next:=off+Z.of_nat n in
 let go s c := Some (State (Running next) s c,[]) in
 let cmp a b:=go (with_zf s (a=?b)) (Some (a<?b)) in
 match op with
 | Load32 r a=>go (set s r (read_le 4 (mem s) (effective s a))) carry
 | Load64 r a=>go (set s r (read_word (mem s) (effective s a))) carry
 | LoadZX8 r a=>go (set s r (mem s (effective s a) mod 256)) carry
 | Load8 r a=>go (low_byte s r (mem s (effective s a))) carry
 | Store8 i=>let '(out,ws):=byte_step (word (origin+off)) i s in
      Some (State (Running next) out carry,ws)
 | CompareImm r k=>cmp (word (regs s r)) k
 | CompareMemImm a imm=>cmp (read_word (mem s) (effective s a)) (word imm)
 | SetNotEqual d=>option_map (fun z=>(State(Running next) (low_byte s d (Z.b2z(negb z))) carry,[])) (flag s)
 | Compare l r=>cmp (word (regs s l)) (word (regs s r))
 | Test r=>go (with_zf s (word(regs s r)=?0)) (Some false)
 | Not32 r=>go (set s r (Z.lnot (regs s r) mod 2^32)) carry
 | Zero32 r=>go (with_zf (set s r 0) true) (Some false)
 | And8 d r=>let v:=Z.land (regs s d mod 256) (regs s r mod 256) in
      go (with_zf (low_byte s d v) (v=?0)) (Some false)
 | Shl32 r imm=>let n:=imm mod 32 in let a:=regs s r mod 2^32 in
      let v:=Z.shiftl a n mod 2^32 in
      if n=?0 then go (set s r v) carry
      else go (with_zf (set s r v) (v=?0)) (Some(Z.testbit a (32-n)))
 | Inc32 r=>let v:=(regs s r+1) mod 2^32 in go (with_zf (set s r v) (v=?0)) carry
 | Dec32 r=>let v:=(regs s r-1) mod 2^32 in go (with_zf (set s r v) (v=?0)) carry
 | Shr32 r imm=>let n:=imm mod 32 in let a:=regs s r mod 2^32 in
      let v:=Z.shiftr a n mod 2^32 in
      if n=?0 then go (set s r v) carry
      else go (with_zf (set s r v) (v=?0)) (Some(Z.testbit a (n-1)))
 | And32 d r=>let v:=Z.land (regs s d) (regs s r) mod 2^32 in
      go (with_zf (set s d v) (v=?0)) (Some false)
 | ExtendByte d r=>go (set s d (regs s r mod 256)) carry
 | StoreByte r a=>let w:=Store (word (origin+off)) (effective s a) 1 (fun _=>regs s r mod 256) in
      Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w])
 | Or32 d r=>let v:=Z.lor (regs s d) (regs s r) mod 2^32 in
      go (with_zf (set s d v) (v=?0)) (Some false)
 | ZeroUpper=>go (CPU (regs s) (fun j r=>Bits.vzeroupper_lane r j 0 (vectors s j r)) (flag s) (mem s)) carry
 | ShrEax=>let v:=regs s 0%nat mod 2^32 in let t:=v/2 in
      go (with_zf (set s 0 t) (t=?0)) (Some (Z.odd v))
 | Inc r=>let t:=word(regs s r+1) in go (with_zf (set s r t) (t=?0)) carry
 | RestoreG r=>go (pop s r) carry
 | Imm64 r k=>go (set s r (word k)) carry
 | Imm32 r k=>go (set s r (k mod 2^32)) carry
 | Test32 r=>go (with_zf s (regs s r mod 2^32=?0)) (Some false)
 | BroadcastG d r=>go (CPU (regs s) (fun j=>Instructions.put (vectors s j) d (regs s r))
                            (flag s) (mem s)) carry
 | SaveG r=>Some (State (Running next) (snd (caller_step origin off (Save r) s)) carry,
                    caller_stores origin off (Save r) s)
 | Copy32 d r=>go (set s d (regs s r mod 2^32)) carry
 | CopyG d r=>go (set s d (regs s r)) carry
 | LeaG d a=>go (set s d (effective s a)) carry
 | Sub64 r k=>let a:=word (regs s r) in let b:=word k in let v:=word (a-b) in
   go (with_zf (set s r v) (v=?0)) (Some (a<?b))
 | Add32 r k=>let m:=2^32 in let a:=regs s r mod m+k mod m in let v:=a mod m in
   go (with_zf (set s r v) (v=?0)) (Some (m<=?a))
 | Compare32 r k=>cmp (regs s r mod 2^32) (k mod 2^32)
 | MoveBelow d r=>option_map (fun b:bool=>(State (Running next)
         (if b then set s d (regs s r) else s) carry,[])) carry
 | Store64 r a=>let w:=qword (word (origin+off)) (effective s a) (regs s r) in
   Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w])
 | LoadY r a=>let base:=effective s a in
   let lanes:=fun j=>if (j<?4)%nat then read_word (mem s) (base+8*Z.of_nat j) else 0 in
   go (CPU (regs s) (fun j=>Instructions.put (vectors s j) r (lanes j)) (flag s) (mem s)) carry
 | StoreAlignedY r a=>
   let dst:=effective s a in
   if dst mod 32=?0 then
     let w:=Store (word (origin+off)) dst 32 (vector_byte (fun j=>vectors s j r)) in
     Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w])
   else None
 | StoreY r a=>let w:=Store (word (origin+off)) (effective s a) 32 (vector_byte (fun j=>vectors s j r)) in
   Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w])
 | VectorMove (VectorMoves.Input i)=>go (IndexedLoads.execute [i] s) carry
 | VectorMove (VectorMoves.Output src base disp)=>
   let w:=vector (word (origin+off)) (word (regs s base+disp)) (fun j=>vectors s j src) in
   Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w])
 | VectorMove (VectorMoves.Extract src base disp high)=>
   let v:=fun j=>vectors s (if high then (4+j)%nat else j) src in
   let w:=Store (word(origin+off)) (word(regs s base+disp)) 32 (vector_byte v) in
   Some(State(Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w])
 | VectorMove (VectorMoves.LowWord src base disp)=>
   let w:=qword (word(origin+off)) (word(regs s base+disp)) (vectors s 0%nat src) in
   Some(State(Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w])
 | AlignedRow i=>let b:=VectorMoves.gpr i in let d:=VectorMoves.offset i in
   let addr:=word(regs s b+d) in let r:=VectorMoves.zmm i in
   if addr mod 64=?0 then
     if VectorMoves.writing i then
       let w:=vector (word(origin+off)) addr (fun j=>vectors s j r) in
       Some(State (Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w])
     else go (vector_dest s r (fun j=>vector_load s j b d)) carry
   else None
 | Add64 r k=>let sum:=word (regs s r)+word k in let v:=word sum in
   go (with_zf (set s r v) (v=?0)) (Some (2^64<=?sum))
 | CallRelative d=>
   let target:=next+d in
   let child:=push s (origin+next) in
   Some (State (Running (word (origin+target)-origin)) child carry,
         [qword (word (origin+off)) (word (regs s 4%nat-8)) (origin+next)])
 | StoreImmediate a k=>let w:=qword (word (origin+off)) (effective s a) k in
   Some (State (Running next) (with_words s (regs s) (commit (mem s) w)) carry,[w])
 | Jump d=>Some (State (Running (next+d)) s carry,[])
 | Branch cc d=>option_map (fun take:bool=>(State (Running (if take then next+d else next)) s carry,[]))
     (eval_condition cc (flag s) carry)
 | QwordOp i=>option_map (fun v=>(State (Running next) v carry,[])) (qword_op (origin+next) s i)
 | AndImmediate r k=>let v:=word (Z.land (regs s r) k) in go (with_zf (set s r v) (v=?0)) (Some false)
 | BroadcastRip r d=>let v:=read_word (mem s) (word (origin+next+d)) in
   go (CPU (regs s) (fun j=>Instructions.put (vectors s j) r v) (flag s) (mem s)) carry
 | Ret=>let '(ip,out):=caller_step 0 0 Return s in Some (State (Returned ip) out carry,[])
 end.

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
 destruct op;cbn [step];try solve [intro E;injection E as <- <-;reflexivity].
 - destruct c as [[]|];intro E;try discriminate;injection E as <- <-;reflexivity.
 - destruct (_=?0);intro E;try discriminate;injection E as <- <-;reflexivity.
 - destruct op;intro E;injection E as <- <-;reflexivity.
 - destruct (eval_condition _ _ _) as [[]|];intro E;try discriminate;injection E as <- <-;reflexivity.
 - destruct (qword_op _ _ _) as [v|] eqn:V;intro E;try discriminate;injection E as <- <-;exact (proj1(qword_state _ _ _ _ V)).
 - destruct (_=?0), (VectorMoves.writing i);intro E;try discriminate;injection E as <- <-;reflexivity.
 - destruct (_=?0);intro E;injection E as <- <-;reflexivity.
 - destruct (_=?0);intro E;injection E as <- <-;reflexivity.
 - destruct (flag s);intro E;try discriminate;injection E as <- <-;reflexivity.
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
