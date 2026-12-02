(* Symbolic execution of eight-lane vector code on the core machine.

   [walk] follows a routine's control flow through its linked images,
   decoding each instruction with the core decoder. Vector data stays
   symbolic: each register holds an argument of a circuit, evaluated per
   lane; each comparison adds a gate; a branch on a mask splits the trace.
   Control flow and the stack are concrete, relative to a representative
   stack top [entry]. [Circuit] defines the trace and gate types. [WalkSound]
   proves each successful result sound for a permission-checked core run. *)
From Coq Require Import List ZArith Bool.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core.theory Require Export Images.
From Machine.sym Require Circuit.
From Machine.sym.assembly Require ScalarFacts.
Import ListNotations.
Local Open Scope Z_scope.

Module MT := Circuit.

Notation gnum := ScalarFacts.gpr_index (only parsing).

(* A vector operand from a register or a stack or input row. *)
Definition vload rows f (s : MT.data) (b : gpr) (d : disp) : option MT.arg :=
  MT.load rows f (gnum b) (disp_value 64 d).

Definition binary (op : vbin) (s : MT.data) (dst a : nat) (y : MT.arg) : option MT.gate :=
  let x := MT.regs s a in
  match op with
  | VPADDQ => Some (MT.AddQ x y) | VPSUBQ => Some (MT.SubQ x y) | VPMULLQ => Some (MT.MulQ x y)
  | VPANDQ => Some (MT.AndQ x y) | VPMINUQ => Some (MT.MinUQ x y)
  | VPMADD52LUQ => Some (MT.MaddQ false (MT.regs s dst) x y)
  | VPMADD52HUQ => Some (MT.MaddQ true (MT.regs s dst) x y)
  | _ => None
  end.

Definition with_flags (s : MT.data) fl :=
  MT.Data (MT.regs s) (MT.masks s) (MT.eax s) fl (MT.count s) (MT.reversed s).
Definition with_eax (s : MT.data) a fl :=
  MT.Data (MT.regs s) (MT.masks s) (Some a) fl (MT.count s) (MT.reversed s).
Definition upper_cleared (s : MT.data) :=
  MT.Data (fun r => if Nat.ltb r 16 then MT.UpperCleared (MT.regs s r) else MT.regs s r)
          (MT.masks s) (MT.eax s) (MT.flags s) (MT.count s) (MT.reversed s).

Fixpoint walk (fuel : nat) rows (images : list image) (bottom entry pc : Z) (f : MT.frame)
    (s : MT.data) : MT.trace MT.exit_registers :=
  match fuel with
  | O => MT.Fault
  | S n =>
    if (bottom <=? MT.sp f) && (MT.sp f <=? entry) && (MT.sp f mod 8 =? 0) then
      match fetch images pc with
      | None => MT.Fault
      | Some (len, i) =>
        let next := pc + Z.of_nat len in
        let go pc f s := walk n rows images bottom entry pc f s in
        let cont o := match o with Some s' => go next f s' | None => MT.Fault end in
        let emit d g := go next f (MT.emit s d g) in
        let emit_mask k g := go next f (MT.emit_mask s k g) in
        match i with
        | VMOV true d O false (VReg a) => go next f (MT.assign s d (MT.regs s a))
        | VMOV false d O false (VMem (Mem b None dd)) =>
            cont (option_map (MT.assign s d) (vload rows f s b dd))
        | VBIN VPXORQ d O false a (VReg b) =>
            if Nat.eqb a b then go next f (MT.assign s d (MT.Lit 0)) else MT.Fault
        | VBIN op d O false a (VReg b) =>
            match binary op s d a (MT.regs s b) with Some g => emit d g | None => MT.Fault end
        | VBIN VPADDQ d O false a (VMem (Mem b None dd)) =>
            match vload rows f s b dd with Some v => emit d (MT.AddQ (MT.regs s a) v) | None => MT.Fault end
        | VBIN VPSUBQ d O false a (VMem (Mem b None dd)) =>
            match vload rows f s b dd with Some v => emit d (MT.SubQ (MT.regs s a) v) | None => MT.Fault end
        | VBIN VPMULLQ d O false a (VBcst (RipRel dd)) =>
            match literal images (next + dd) with
            | Some z => emit d (MT.MulQ (MT.regs s a) (MT.Lit z)) | None => MT.Fault end
        | VSHIFT true d a cnt => emit d (MT.LeftQ (MT.regs s a) (Z.to_nat cnt))
        | VSHIFT false d a cnt => emit d (MT.ShiftQ (MT.regs s a) (Z.to_nat cnt))
        | VPBROADCASTQm d (RipRel dd) =>
            cont (option_map (fun z => MT.assign s d (MT.Lit z)) (literal images (next + dd)))
        | VPCMPUQ k O a (VBcst (RipRel dd)) 1 =>
            match literal images (next + dd) with
            | Some z => emit_mask k (MT.LessUQ (MT.regs s a) (MT.Lit z)) | None => MT.Fault end
        | VPCMPEQQ k O a (VReg b) => emit_mask k (MT.EqQ (MT.regs s a) (MT.regs s b))
        | KBIN KOR k a b =>
            match MT.masks s a, MT.masks s b with
            | Some x, Some y => emit_mask k (MT.OrK x y) | _, _ => MT.Fault end
        | KORTESTW k k' =>
            if Nat.eqb k k' then
              match MT.masks s k with
              | Some a => go next f (with_flags s (MT.MaskTest a)) | None => MT.Fault end
            else MT.Fault
        | KMOVWrk RAX k =>
            match MT.masks s k with
            | Some a => go next f (with_eax s a (MT.flags s)) | None => MT.Fault end
        | ALUri Cmp W32 RAX imm ImmAcc =>
            match MT.eax s with
            | Some a => go next f (with_flags s (MT.EaxCompare a imm)) | None => MT.Fault end
        | ALUrr Xor W32 RAX RAX => go next f (with_eax s (MT.Lit 0) (MT.MaskTest (MT.Lit 0)))
        | JCC CondNE true d =>
            match MT.cmp s with
            | Some (a, imm) => MT.Branch (rev (MT.reversed s)) a imm (go next f s) (go (next + d) f s)
            | None => MT.Fault end
        | JCC CondE false d =>
            match MT.cmp s with
            | Some (a, imm) => MT.Branch (rev (MT.reversed s)) a imm (go (next + d) f s) (go next f s)
            | None => MT.Fault end
        | JMP false d => go (next + d) f s
        | VMOVstore false (Mem RSP None dd) O src =>
            let addr := MT.sp f + disp_value 64 dd in
            MT.Written (MT.Access pc 4 addr (MT.VectorLanes (MT.reversed s) (MT.regs s src)))
              (if (MT.sp f <=? addr) && (addr + 64 <=? entry) && (addr mod 8 =? 0)
               then go next (MT.write_vec f addr (MT.regs s src)) s else MT.Fault)
        | PUSH RBP =>
            MT.Written (MT.Access pc 4 (MT.sp f - 8) MT.IncomingBP)
              (match MT.bp f with None => go next (MT.push f MT.SavedBP) s | _ => MT.Fault end)
        | MOVrr W64 RBP RSP => go next (MT.Frame (MT.sp f) (Some (MT.sp f)) (MT.stack f)) s
        | ALUri And W64 RSP (-64) Imm8 =>
            let addr := MT.sp f - MT.sp f mod 64 in
            go next (MT.Frame addr (MT.bp f) (MT.stack f)) (with_flags s (MT.AlignedStack addr))
        | ALUri Sub W64 RSP k Imm32 =>
            go next (MT.Frame (MT.sp f - k) (MT.bp f) (MT.stack f))
              (with_flags s (MT.SubtractedStack (MT.sp f) k))
        | MOVrr W64 RSP RBP =>
            match MT.bp f with
            | Some addr => go next (MT.Frame addr (MT.bp f) (MT.stack f)) s | None => MT.Fault end
        | POP RBP =>
            match MT.stack f (MT.sp f) with
            | Some MT.SavedBP => go next (MT.Frame (MT.sp f + 8) None (MT.stack f)) s
            | _ => MT.Fault end
        | CALL d =>
            MT.Written (MT.Access pc 4 (MT.sp f - 8) (MT.ReturnAddress next))
              (go (next + d) (MT.push f (MT.CodePC next)) s)
        | RET =>
            match MT.stack f (MT.sp f) with
            | Some (MT.CodePC target) => go target (MT.pop f) s
            | Some MT.CallerPC =>
                match MT.bp f, MT.eax s with
                | None, Some a =>
                    if MT.sp f =? entry
                    then MT.Exit (rev (MT.reversed s)) a
                           (MT.ExitRegisters (MT.regs s) (MT.masks s) (MT.flags s))
                    else MT.Fault
                | _, _ => MT.Fault end
            | _ => MT.Fault end
        | VZEROUPPER => go next f (upper_cleared s)
        | _ => MT.Fault
        end
      end
    else MT.Fault
  end.

(* The trace of a routine entered at [start] with the stack [pad] words
   below a 64-byte boundary, and [depth] bytes of private stack. *)
Definition routine fuel depth rows pad (images : list image) start :=
  let entry := 8 + 16 * Z.of_nat pad in
  walk fuel rows images (entry - depth) entry start (MT.initial_frame entry) MT.initial_data.
