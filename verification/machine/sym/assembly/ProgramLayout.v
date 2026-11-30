From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.Instructions.
From Machine.core Require State Instr Encode.
Import ListNotations.
Open Scope Z_scope.

(* Symbol-relative instruction addresses. A vector fragment is a shared list
   of straight-line instructions, expanded in place by both the encoder and
   the interpreter. These are the scalar operand forms supported so far. *)
Inductive operation :=
| Mov32 (dst : nat) (imm : Z) | MovAbsRax (imm : Z)
| BroadcastRax (dst : nat) | AdjustRsp (subtract : bool) (imm : Z)
| Lea (dst base : State.gpr) (disp : Z) | Dec32 (dst : State.gpr)
| LoadZmm (dst base : nat) (disp : Z) | StoreZmm (src base : nat) (disp : Z)
| VectorCode (fragment : nat) | ZeroUpper
| MovReg (dst src : nat) | AlignRsp64
| MovRaxImm32 (imm : Z)
| Test32 (reg : nat) (mask : Z) | Cmp32Imm8 (reg : nat) (imm : Z).
Inductive exit := Next | CallRel32 (disp : Z) | JneRel8 (disp : Z) | Ret | PushRbp | PopRbp
| JeRel8 (disp : Z) | JmpRel8 (disp : Z) | JmpRel32 (disp : Z).
Record block := Block { start : Z; body : list operation; terminator : exit }.
Inductive section := Code (b : block) | Padding (bytes : list Z).
Record program := Program { fragments : list (list instruction); sections : list section }.

Definition lookup_fragment p id := nth_error (fragments p) id.
(* Total serialization/proof view. Execution must resolve the reference with
   lookup_fragment first; an absent fragment is never an empty execution. *)
Definition fragment_code p id := match lookup_fragment p id with
 | Some code => code | None => [] end.
(* Each operation and exit is one or more core instructions; their bytes
   are the core encoder's. *)
Definition gpr_nat (n : nat) : State.gpr :=
  match State.gpr_of_num (Z.of_nat n) with Some g => g | None => State.RAX end.
Definition op_instrs p op : list Instr.instr := match op with
 | Mov32 d n => [Instr.MOVri32 (gpr_nat d) n]
 | Test32 r mask => [Instr.TESTri (gpr_nat r) mask]
 | Cmp32Imm8 r n => [Instr.ALUri Instr.Cmp Instr.W32 (gpr_nat r) n Instr.Imm8]
 | MovAbsRax n => [Instr.MOVri64 State.RAX n]
 | MovRaxImm32 n => [Instr.MOVrsi State.RAX n]
 | BroadcastRax d => [Instr.VPBROADCASTQr d State.RAX]
 | AdjustRsp sub n => [Instr.ALUri (if sub then Instr.Sub else Instr.Add) Instr.W64 State.RSP n Instr.Imm32]
 | Lea dst base d => [Instr.LEA dst (Instr.Mem base None (Encode.disp_for 1 base d))]
 | Dec32 dst => [Instr.DEC Instr.W32 dst]
 | LoadZmm d b n => [Instr.VMOV false d 0 false (Instr.VMem (Instr.Mem (gpr_nat b) None (Encode.disp_for 64 (gpr_nat b) n)))]
 | StoreZmm s b n => [Instr.VMOVstore false (Instr.Mem (gpr_nat b) None (Encode.disp_for 64 (gpr_nat b) n)) 0 s]
 | VectorCode id => flat_map (fun i => match to_core i with Some c => [c] | None => [] end) (fragment_code p id)
 | ZeroUpper => [Instr.VZEROUPPER]
 | MovReg d s => [Instr.MOVrr Instr.W64 (gpr_nat d) (gpr_nat s)]
 | AlignRsp64 => [Instr.ALUri Instr.And Instr.W64 State.RSP (-64) Instr.Imm8]
 end.
Definition exit_instrs e : list Instr.instr := match e with
 | Next => [] | CallRel32 d => [Instr.CALL d]
 | JneRel8 d => [Instr.JCC Instr.CondNE true d] | Ret => [Instr.RET]
 | JeRel8 d => [Instr.JCC Instr.CondE true d] | JmpRel8 d => [Instr.JMP true d]
 | JmpRel32 d => [Instr.JMP false d]
 | PushRbp => [Instr.PUSH State.RBP] | PopRbp => [Instr.POP State.RBP] end.
Definition op_bytes p op := flat_map Encode.encode (op_instrs p op).
Definition exit_bytes e := flat_map Encode.encode (exit_instrs e).
Definition block_bytes p b := flat_map (op_bytes p) (body b) ++ exit_bytes (terminator b).
Definition image p := flat_map (fun s => match s with
 | Code b => block_bytes p b | Padding bytes => bytes end) (sections p).
Definition after p b := start b + Z.of_nat (length (block_bytes p b)).
Fixpoint lookup ss pc := match ss with
 | [] => None
 | Code b :: rest => if start b =? pc then Some b else lookup rest pc
 | Padding _ :: rest => lookup rest pc end.
Notation unsigned := Bits.fits_unsigned (only parsing).
Notation signed := Bits.fits_signed (only parsing).
Definition valid_op p op := match op with
 | Mov32 d n => Nat.ltb d 8 && unsigned 32 n
 | MovAbsRax n => unsigned 64 n | BroadcastRax d => Nat.ltb d 32
 (* Only nonnegative immediates: sign extension is then the identity. *)
 | MovRaxImm32 n => unsigned 31 n
 | AdjustRsp _ n | Lea _ _ n => signed 32 n
 | Test32 r n => Nat.ltb r 8 && unsigned 32 n
 | Cmp32Imm8 r n => Nat.ltb r 8 && signed 8 n
 | Dec32 _ | ZeroUpper | AlignRsp64 => true
 | MovReg d s => Nat.ltb d 16 && Nat.ltb s 16
 | LoadZmm d b n | StoreZmm d b n => encodable (d, Load b n)
 | VectorCode id => match lookup_fragment p id with
   | Some code => forallb encodable code | None => false end
 end.
Definition starts_block p pc := match lookup (sections p) pc with Some _ => true | None => false end.
Definition valid_exit p b := let n := after p b in match terminator b with
 | Next | PushRbp | PopRbp => starts_block p n | Ret => true
 | CallRel32 d => signed 32 d && starts_block p (n+d) && starts_block p n
 | JneRel8 d | JeRel8 d => signed 8 d && starts_block p (n+d) && starts_block p n
 | JmpRel8 d => signed 8 d && starts_block p (n+d)
 | JmpRel32 d => signed 32 d && starts_block p (n+d) end.
Fixpoint layout_ok p pc ss := match ss with
 | [] => true
 | Padding bytes :: rest => forallb (unsigned 8) bytes && layout_ok p (pc+Z.of_nat (length bytes)) rest
 | Code b :: rest => (start b =? pc) && (pc <? after p b) &&
     forallb (valid_op p) (body b) && valid_exit p b && layout_ok p (after p b) rest end.
Definition valid_program p := starts_block p 0 && layout_ok p 0 (sections p).
