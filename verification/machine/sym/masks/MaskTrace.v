From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.assembly.ProgramLayout.
From Machine.core Require State Instr Encode.
From Machine.sym Require Circuit.
Include Circuit.
Import ListNotations. Local Open Scope Z_scope.

(* Displacements are relative to the end of the encoded instruction. Existing
   register and memory encoders are shared with the block machine. *)
Inductive ins :=
| Vector (i:instruction) | Store (src base:nat) (disp:Z)
| MemALU (sub:bool) (dst src base:nat) (disp:Z)
| RipBroadcast (dst:nat) (disp:Z) | CompareQ (k a b:nat)
| OrMask (k a b:nat) | KmovEax (k:nat) | CmpEax (imm:Z) | Je (disp:Z)
| RipMul (dst src:nat) (disp:Z) | MinUnsigned (dst a b:nat)
| RipLessUnsigned (k src:nat) (disp:Z) | TestMask (k:nat) | Jne8 (disp:Z)
| Jump (disp:Z) | ZeroEax
| PushBP | SetBP | AlignSP | SubSP (size:Z) | RestoreSP | PopBP | Call (disp:Z) | Return | VZeroUpper.
(* Each operation is one core instruction; its bytes are the core encoder's. *)
Definition core_of i : list Instr.instr := match i with
 | Vector v=>match to_core v with Some c=>[c] | None=>[] end
 | Store s b d=>[Instr.VMOVstore false (Instr.Mem (gpr_nat b) None (Encode.disp_for 64 (gpr_nat b) d)) 0 s]
 | MemALU sub r v b d=>[Instr.VBIN (if sub then Instr.VPSUBQ else Instr.VPADDQ) r 0 false v
     (Instr.VMem (Instr.Mem (gpr_nat b) None (Encode.disp_for 64 (gpr_nat b) d)))]
 | RipBroadcast r d=>[Instr.VPBROADCASTQm r (Instr.RipRel d)]
 | RipMul r a d=>[Instr.VBIN Instr.VPMULLQ r 0 false a (Instr.VBcst (Instr.RipRel d))]
 | RipLessUnsigned k a d=>[Instr.VPCMPUQ k 0 a (Instr.VBcst (Instr.RipRel d)) 1]
 | MinUnsigned r a b=>[Instr.VBIN Instr.VPMINUQ r 0 false a (Instr.VReg b)]
 | TestMask k=>[Instr.KORTESTW k k]
 | Jne8 d=>[Instr.JCC Instr.CondNE true d] | Jump d=>[Instr.JMP false d]
 | ZeroEax=>[Instr.ALUrr Instr.Xor Instr.W32 State.RAX State.RAX]
 | CompareQ k a b=>[Instr.VPCMPEQQ k 0 a (Instr.VReg b)]
 | OrMask k a b=>[Instr.KBIN Instr.KOR k a b]
 | KmovEax k=>[Instr.KMOVWrk State.RAX k]
 | CmpEax n=>[Instr.ALUri Instr.Cmp Instr.W32 State.RAX n Instr.ImmAcc]
 | Je d=>[Instr.JCC Instr.CondE false d]
 | PushBP=>exit_instrs PushRbp | PopBP=>exit_instrs PopRbp
 | SetBP=>op_instrs (Program [] []) (MovReg 5 4)
 | RestoreSP=>op_instrs (Program [] []) (MovReg 4 5)
 | SubSP n=>op_instrs (Program [] []) (AdjustRsp true n)
 | AlignSP=>op_instrs (Program [] []) AlignRsp64 | Call d=>exit_instrs (CallRel32 d)
 | Return=>exit_instrs Ret | VZeroUpper=>op_instrs (Program [] []) ZeroUpper end.
Definition encoding i := flat_map Encode.encode (core_of i).
Definition legal i := match i with
 | Vector v=>encodable v | Store s b d=>encodable (s,Load b d)
 | MemALU _ r a b d=>Nat.ltb a 32 && encodable (r,Load b d)
 | RipBroadcast r d=>Nat.ltb r 32 && signed 32 d
 | CompareQ k a b=>Nat.ltb k 8 && Nat.ltb a 32 && Nat.ltb b 32
 | OrMask k a b=>Nat.ltb k 8 && Nat.ltb a 8 && Nat.ltb b 8 | KmovEax k=>Nat.ltb k 8
 | RipMul r a d=>Nat.ltb r 32 && Nat.ltb a 32 && signed 32 d
 | RipLessUnsigned k a d=>Nat.ltb k 8 && Nat.ltb a 32 && signed 32 d
 | MinUnsigned r a b=>Nat.ltb r 32 && Nat.ltb a 32 && Nat.ltb b 32
 | TestMask k=>Nat.ltb k 8 | Jne8 d=>signed 8 d | Jump d=>signed 32 d
 | CmpEax n=>unsigned 32 n | Call d | Je d | SubSP d=>signed 32 d | _=>true end.
Inductive part := Op (i:ins) | Literal (bytes:list Z).
Definition bytes p := flat_map (fun s=>match s with Op i=>encoding i|Literal bs=>bs end) p.
Definition well_formed := forallb (fun s=>match s with Op i=>legal i | Literal bs=>forallb (unsigned 8) bs end).

(* A lifted vector write either copies an existing word or appends a gate.
   CircuitFacts.lower_vector_correct checks this translation against bits. *)
Inductive rhs := Existing (a : arg) | Compute (g : gate).

Definition lower_vector (read : nat -> Z -> option arg) (v : nat -> arg) dst op :=
  match op with
  | Copy a => Some (Existing (v a))
  | Load b d => option_map Existing (read b d)
  | Xor a b => if Nat.eqb a b then Some (Existing (Lit 0)) else None
  | Add a b => Some (Compute (AddQ (v a) (v b)))
  | Sub a b => Some (Compute (SubQ (v a) (v b)))
  | Mul a b => Some (Compute (MulQ (v a) (v b)))
  | And a b => Some (Compute (AndQ (v a) (v b)))
  | Shl a n => Some (Compute (LeftQ (v a) n))
  | Shr a n => Some (Compute (ShiftQ (v a) n))
  | Madd high a b => Some (Compute (MaddQ high (v dst) (v a) (v b)))
  | _ => None
  end.
