From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.Instructions.
From Machine.core Require State Instr Encode.
Import ListNotations.
Open Scope Z_scope.

(* Symbol-relative instruction addresses. A block body lists core
   instructions and vector fragments. A fragment is a shared list of
   straight-line instructions, expanded in place by both the encoder and
   the interpreter. These are the scalar operand forms supported so far. *)
Notation gpr_nat := Instructions.gpr_nat (only parsing).
Definition Mov32 (dst : nat) (imm : Z) := Instr.MOVri32 (gpr_nat dst) imm.
Definition MovAbsRax (imm : Z) := Instr.MOVri64 State.RAX imm.
Definition BroadcastRax (dst : nat) := Instr.VPBROADCASTQr dst State.RAX.
Definition AdjustRsp (subtract : bool) (imm : Z) :=
 Instr.ALUri (if subtract then Instr.Sub else Instr.Add) Instr.W64 State.RSP imm Instr.Imm32.
Definition Lea (dst base : State.gpr) (disp : Z) :=
 Instr.LEA dst (Instr.Mem base None (Encode.disp_for 1 base disp)).
Definition Dec32 (dst : State.gpr) := Instr.DEC Instr.W32 dst.
Definition LoadZmm (dst base : nat) (disp : Z) := Instr.VMOV false dst 0 false (vector_at base disp).
Definition StoreZmm (src base : nat) (disp : Z) :=
 Instr.VMOVstore false (Instr.Mem (gpr_nat base) None (Encode.disp_for 64 (gpr_nat base) disp)) 0 src.
Definition ZeroUpper := Instr.VZEROUPPER.
Definition MovReg (dst src : nat) := Instr.MOVrr Instr.W64 (gpr_nat dst) (gpr_nat src).
Definition AlignRsp64 := Instr.ALUri Instr.And Instr.W64 State.RSP (-64) Instr.Imm8.
Definition MovRaxImm32 (imm : Z) := Instr.MOVrsi State.RAX imm.
Definition Test32 (reg : nat) (mask : Z) := Instr.TESTri (gpr_nat reg) mask.
Definition Cmp32Imm8 (reg : nat) (imm : Z) := Instr.ALUri Instr.Cmp Instr.W32 (gpr_nat reg) imm Instr.Imm8.
(* A block ends with one control-flow instruction, or with none and falls
   through. *)
Definition Next : option Instr.instr := None.
Definition CallRel32 (disp : Z) := Instr.CALL disp.
Definition JneRel8 (disp : Z) := Instr.JCC Instr.CondNE true disp.
Definition Ret := Instr.RET.
Definition PushRbp := Instr.PUSH State.RBP.
Definition PopRbp := Instr.POP State.RBP.
Definition JeRel8 (disp : Z) := Instr.JCC Instr.CondE true disp.
Definition JmpRel8 (disp : Z) := Instr.JMP true disp.
Definition JmpRel32 (disp : Z) := Instr.JMP false disp.

(* A body lists core instructions and references to the fragment table. *)
Inductive piece := Plain (i : Instr.instr) | VectorCode (fragment : nat).
Record block := Block { start : Z; body : list piece; terminator : option Instr.instr }.
Inductive section := Code (b : block) | Padding (bytes : list Z).
Record program := Program { fragments : list (list instruction); sections : list section }.

Definition lookup_fragment p id := nth_error (fragments p) id.
(* Total serialization/proof view. Execution must resolve the reference with
   lookup_fragment first; an absent fragment is never an empty execution. *)
Definition fragment_code p id := match lookup_fragment p id with
 | Some code => code | None => [] end.
(* The bytes of a block are the core encoder's. *)
Definition op_instrs p op : list Instr.instr := match op with
 | Plain i => [i] | VectorCode id => fragment_code p id end.
Definition exit_instrs (e : option Instr.instr) : list Instr.instr := match e with
 | Some i => [i] | None => [] end.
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
(* Exactly the forms above, with operands in range. *)
Definition valid_instr (i : Instr.instr) :=
 let low r := Nat.ltb (Z.to_nat (State.gpr_num r)) 8 in
 match i with
 | Instr.MOVri32 d n | Instr.TESTri d n => low d && unsigned 32 n
 | Instr.MOVri64 State.RAX n => unsigned 64 n
 | Instr.VPBROADCASTQr d State.RAX => Nat.ltb d 32
 (* Only nonnegative immediates: sign extension is then the identity. *)
 | Instr.MOVrsi State.RAX n => unsigned 31 n
 | Instr.ALUri (Instr.Sub | Instr.Add) Instr.W64 State.RSP n Instr.Imm32 => signed 32 n
 | Instr.ALUri Instr.Cmp Instr.W32 r n Instr.Imm8 => low r && signed 8 n
 | Instr.ALUri Instr.And Instr.W64 State.RSP (-64) Instr.Imm8
 | Instr.DEC Instr.W32 _ | Instr.VZEROUPPER | Instr.MOVrr Instr.W64 _ _ => true
 | Instr.LEA _ (Instr.Mem _ None _)
 | Instr.VMOV false _ O false (Instr.VMem (Instr.Mem _ None _))
 | Instr.VMOVstore false (Instr.Mem _ None _) O _ => Instr.valid i
 | _ => false end.
Definition valid_op p op := match op with
 | Plain i => valid_instr i
 | VectorCode id => match lookup_fragment p id with
   | Some code => forallb encodable code | None => false end
 end.
Definition starts_block p pc := match lookup (sections p) pc with Some _ => true | None => false end.
Definition valid_exit p b := let n := after p b in match terminator b with
 | None | Some (Instr.PUSH State.RBP) | Some (Instr.POP State.RBP) => starts_block p n
 | Some Instr.RET => true
 | Some (Instr.CALL d) => signed 32 d && starts_block p (n+d) && starts_block p n
 | Some (Instr.JCC (Instr.CondNE | Instr.CondE) true d) =>
     signed 8 d && starts_block p (n+d) && starts_block p n
 | Some (Instr.JMP short d) => signed (if short then 8 else 32) d && starts_block p (n+d)
 | Some _ => false end.
Fixpoint layout_ok p pc ss := match ss with
 | [] => true
 | Padding bytes :: rest => forallb (unsigned 8) bytes && layout_ok p (pc+Z.of_nat (length bytes)) rest
 | Code b :: rest => (start b =? pc) && (pc <? after p b) &&
     forallb (valid_op p) (body b) && valid_exit p b && layout_ok p (after p b) rest end.
Definition valid_program p := starts_block p 0 && layout_ok p 0 (sections p).

(* The instructions [valid_instr] admits, one case per form and in the order
   the forms are defined. An operand keeps its core register or address. *)
Inductive scalar_shape : Instr.instr -> Prop :=
| Mov32Shape d n : scalar_shape (Instr.MOVri32 d n)
| MovAbsRaxShape n : scalar_shape (Instr.MOVri64 State.RAX n)
| BroadcastRaxShape d : scalar_shape (Instr.VPBROADCASTQr d State.RAX)
| AdjustRspShape (sub : bool) n :
    scalar_shape (Instr.ALUri (if sub then Instr.Sub else Instr.Add) Instr.W64 State.RSP n Instr.Imm32)
| LeaShape dst base d : scalar_shape (Instr.LEA dst (Instr.Mem base None d))
| Dec32Shape dst : scalar_shape (Instr.DEC Instr.W32 dst)
| LoadZmmShape d base disp :
    scalar_shape (Instr.VMOV false d 0 false (Instr.VMem (Instr.Mem base None disp)))
| StoreZmmShape s base disp : scalar_shape (Instr.VMOVstore false (Instr.Mem base None disp) 0 s)
| ZeroUpperShape : scalar_shape Instr.VZEROUPPER
| MovRegShape d s : scalar_shape (Instr.MOVrr Instr.W64 d s)
| AlignRsp64Shape : scalar_shape (Instr.ALUri Instr.And Instr.W64 State.RSP (-64) Instr.Imm8)
| MovRaxImm32Shape n : scalar_shape (Instr.MOVrsi State.RAX n)
| Test32Shape r mask : scalar_shape (Instr.TESTri r mask)
| Cmp32Imm8Shape r n : scalar_shape (Instr.ALUri Instr.Cmp Instr.W32 r n Instr.Imm8).
Lemma valid_scalar_shape i : valid_instr i = true -> scalar_shape i.
Proof.
 destruct i; try discriminate.
 - destruct w; try discriminate; intros _; constructor.
 - intros _; constructor.
 - destruct dst; try discriminate; intros _; constructor.
 - destruct dst; try discriminate; intros _; constructor.
 - destruct a as [base [ix|] d|rel]; try discriminate; intros _; constructor.
 - destruct op, w, dst, e; try discriminate;
   first [exact (fun _ => AdjustRspShape true _) | exact (fun _ => AdjustRspShape false _) |
          intros _; constructor | idtac].
   all: destruct imm as [|q|q]; try discriminate; do 7 (destruct q as [q|q|]; try discriminate).
   intros _; constructor.
 - intros _; constructor.
 - destruct w; try discriminate; intros _; constructor.
 - destruct aligned, k as [|k], zero, src as [z|[base [ix|] d|rel]|m]; try discriminate; intros _; constructor.
 - destruct aligned, a as [base [ix|] d|rel], k as [|k]; try discriminate; intros _; constructor.
 - destruct src; try discriminate; intros _; constructor.
 - intros _; constructor.
Qed.

(* The terminators the block interpreter executes. *)
Inductive exit_shape : option Instr.instr -> Prop :=
| NextShape : exit_shape None
| CallShape d : exit_shape (Some (Instr.CALL d))
| JneShape d : exit_shape (Some (Instr.JCC Instr.CondNE true d))
| RetShape : exit_shape (Some Instr.RET)
| PushShape : exit_shape (Some (Instr.PUSH State.RBP))
| PopShape : exit_shape (Some (Instr.POP State.RBP))
| JeShape d : exit_shape (Some (Instr.JCC Instr.CondE true d))
| JmpShape short d : exit_shape (Some (Instr.JMP short d)).
