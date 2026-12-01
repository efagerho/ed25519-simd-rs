From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions.
From Machine.core Require Bits State Instr Encode Step.
From Machine.sym Require Circuit.
Include Circuit.
Import ListNotations. Local Open Scope Z_scope.

(* A mask listing is made of core instructions, written with the names
   below. Displacements are relative to the end of the encoded instruction. *)
Definition Vector (i:instruction) : Instr.instr := i.
Definition Store (src base:nat) (disp:Z) :=
 Instr.VMOVstore false (Instr.Mem (gpr_nat base) None (Encode.disp_for 64 (gpr_nat base) disp)) 0 src.
Definition MemALU (sub:bool) (dst src base:nat) (disp:Z) :=
 Instr.VBIN (if sub then Instr.VPSUBQ else Instr.VPADDQ) dst 0 false src (vector_at base disp).
Definition RipBroadcast (dst:nat) (disp:Z) := Instr.VPBROADCASTQm dst (Instr.RipRel disp).
Definition CompareQ (k a b:nat) := Instr.VPCMPEQQ k 0 a (Instr.VReg b).
Definition OrMask (k a b:nat) := Instr.KBIN Instr.KOR k a b.
Definition KmovEax (k:nat) := Instr.KMOVWrk State.RAX k.
Definition CmpEax (imm:Z) := Instr.ALUri Instr.Cmp Instr.W32 State.RAX imm Instr.ImmAcc.
Definition Je (disp:Z) := Instr.JCC Instr.CondE false disp.
Definition RipMul (dst src:nat) (disp:Z) :=
 Instr.VBIN Instr.VPMULLQ dst 0 false src (Instr.VBcst (Instr.RipRel disp)).
Definition MinUnsigned (dst a b:nat) := Instr.VBIN Instr.VPMINUQ dst 0 false a (Instr.VReg b).
Definition RipLessUnsigned (k src:nat) (disp:Z) :=
 Instr.VPCMPUQ k 0 src (Instr.VBcst (Instr.RipRel disp)) 1.
Definition TestMask (k:nat) := Instr.KORTESTW k k.
Definition Jne8 (disp:Z) := Instr.JCC Instr.CondNE true disp.
Definition Jump (disp:Z) := Instr.JMP false disp.
Definition ZeroEax := Instr.ALUrr Instr.Xor Instr.W32 State.RAX State.RAX.
Definition PushBP := Instr.PUSH State.RBP.
Definition SetBP := Instr.MOVrr Instr.W64 State.RBP State.RSP.
Definition AlignSP := Instr.ALUri Instr.And Instr.W64 State.RSP (-64) Instr.Imm8.
Definition SubSP (size:Z) := Instr.ALUri Instr.Sub Instr.W64 State.RSP size Instr.Imm32.
Definition RestoreSP := Instr.MOVrr Instr.W64 State.RSP State.RBP.
Definition PopBP := Instr.POP State.RBP.
Definition Call (disp:Z) := Instr.CALL disp.
Definition Return := Instr.RET.
Definition VZeroUpper := Instr.VZEROUPPER.
Notation encoding := Encode.encode (only parsing).
(* The forms above, with operands the core encodes, and the kernel
   instructions. The immediate of CmpEax is read as an unsigned word, as a
   disassembly prints it. *)
Definition legal (i:Instr.instr) := match i with
 | Instr.VMOVstore false (Instr.Mem _ None _) O _
 | Instr.VBIN (Instr.VPADDQ | Instr.VPSUBQ) _ O false _ (Instr.VMem (Instr.Mem _ None _))
 | Instr.VPBROADCASTQm _ (Instr.RipRel _) | Instr.VPCMPEQQ _ O _ (Instr.VReg _)
 | Instr.KBIN Instr.KOR _ _ _ | Instr.KMOVWrk State.RAX _ | Instr.JCC Instr.CondE false _
 | Instr.VBIN Instr.VPMULLQ _ O false _ (Instr.VBcst (Instr.RipRel _))
 | Instr.VBIN Instr.VPMINUQ _ O false _ (Instr.VReg _)
 | Instr.VPCMPUQ _ O _ (Instr.VBcst (Instr.RipRel _)) 1
 | Instr.JCC Instr.CondNE true _ | Instr.JMP false _
 | Instr.ALUrr Instr.Xor Instr.W32 State.RAX State.RAX
 | Instr.PUSH State.RBP | Instr.MOVrr Instr.W64 State.RBP State.RSP
 | Instr.ALUri Instr.And Instr.W64 State.RSP (-64) Instr.Imm8
 | Instr.ALUri Instr.Sub Instr.W64 State.RSP _ Instr.Imm32
 | Instr.MOVrr Instr.W64 State.RSP State.RBP | Instr.POP State.RBP
 | Instr.CALL _ | Instr.RET | Instr.VZEROUPPER => Instr.valid i
 | Instr.KORTESTW a b => Nat.eqb a b && Instr.valid i
 | Instr.ALUri Instr.Cmp Instr.W32 State.RAX n Instr.ImmAcc => Bits.fits_unsigned 32 n
 | _ => encodable i end.
Inductive part := Op (i:Instr.instr) | Literal (bytes:list Z).
Definition bytes p := flat_map (fun s=>match s with Op i=>encoding i|Literal bs=>bs end) p.
Definition well_formed := forallb (fun s=>match s with Op i=>legal i | Literal bs=>forallb (Bits.fits_unsigned 8) bs end).

(* A lifted vector write either copies an existing word or appends a gate.
   LowerVector.lower_vector_correct checks this translation against bits. *)
Inductive rhs := Existing (a : arg) | Compute (g : gate).

Definition lower_vector (read : nat -> Z -> option arg) (v : nat -> arg) (i : instruction) :=
  match i with
  | Instr.VMOV _ _ _ _ (Instr.VReg a) => Some (Existing (v a))
  | Instr.VMOV _ _ _ _ (Instr.VMem (Instr.Mem g None d)) =>
      option_map Existing (read (Z.to_nat (State.gpr_num g)) (Step.disp_value 64 d))
  | Instr.VBIN op dst _ _ a (Instr.VReg b) =>
      match op with
      | Instr.VPXORQ => if Nat.eqb a b then Some (Existing (Lit 0)) else None
      | Instr.VPADDQ => Some (Compute (AddQ (v a) (v b)))
      | Instr.VPSUBQ => Some (Compute (SubQ (v a) (v b)))
      | Instr.VPMULLQ => Some (Compute (MulQ (v a) (v b)))
      | Instr.VPANDQ => Some (Compute (AndQ (v a) (v b)))
      | Instr.VPMADD52LUQ => Some (Compute (MaddQ false (v dst) (v a) (v b)))
      | Instr.VPMADD52HUQ => Some (Compute (MaddQ true (v dst) (v a) (v b)))
      | _ => None
      end
  | Instr.VSHIFT true _ a n => Some (Compute (LeftQ (v a) (Z.to_nat n)))
  | Instr.VSHIFT false _ a n => Some (Compute (ShiftQ (v a) (Z.to_nat n)))
  | _ => None
  end.
