(* One instruction type for the modeled x86-64 subset.

   An instruction value corresponds to exactly one byte encoding. Where the
   architecture offers several encodings of the same operation, the choice is
   part of the value: a displacement records whether it is absent, one byte
   or four, and an immediate records its encoded size. The semantics ignore
   those choices. [valid] holds exactly for the values that have an encoding. *)
From Coq Require Import ZArith List Bool.
From Machine.core Require Import Bits State.
Import ListNotations.
Local Open Scope Z_scope.

Inductive scale := S1 | S2 | S4 | S8.
Definition scale_code (s : scale) : Z := match s with S1 => 0 | S2 => 1 | S4 => 2 | S8 => 3 end.
Definition scale_factor (s : scale) : Z := match s with S1 => 1 | S2 => 2 | S4 => 4 | S8 => 8 end.

(* [Disp8 d] holds the signed encoded byte. EVEX instructions multiply it
   by their tuple size when they compute the address. *)
Inductive disp := NoDisp | Disp8 (d : Z) | Disp32 (d : Z).

Inductive addr :=
| Mem (base : gpr) (index : option (gpr * scale)) (d : disp)
| RipRel (d : Z).        (* relative to the address after this instruction *)

Inductive width := W32 | W64.
Definition width_bits (w : width) : Z := match w with W32 => 32 | W64 => 64 end.

(* The opcode extension of the classic two-operand group. *)
Inductive alu := Add | Or | And | Sub | Xor | Cmp.
Definition alu_code (op : alu) : Z :=
  match op with Add => 0 | Or => 1 | And => 4 | Sub => 5 | Xor => 6 | Cmp => 7 end.

(* Conditions that depend only on the carry and zero flags. *)
Inductive cond := CondB | CondAE | CondE | CondNE | CondA.
Definition cond_code (c : cond) : Z :=
  match c with CondB => 2 | CondAE => 3 | CondE => 4 | CondNE => 5 | CondA => 7 end.

(* How an immediate operand of the two-operand group is encoded: a
   sign-extended byte, four bytes, or the short form for RAX/EAX. *)
Inductive immenc := Imm8 | Imm32 | ImmAcc.

(* The second source of an EVEX instruction: a register, a full 64-byte
   memory operand, or one qword broadcast to every lane. *)
Inductive vsrc := VReg (z : nat) | VMem (a : addr) | VBcst (a : addr).

Inductive vbin :=
| VPADDQ | VPSUBQ | VPMULLQ | VPXORQ | VPANDQ | VPORQ | VPMINUQ
| VPMADD52LUQ | VPMADD52HUQ | VPUNPCKLQDQ | VPUNPCKHQDQ | VPERMT2Q.

Inductive kbin := KAND | KANDN | KOR | KXNOR | KXOR.
(* Byte-lane operations on two registers, EVEX.W0. *)
Inductive vbinb := VPSUBB | VPUNPCKLBW | VPUNPCKHBW | VPSHUFB | VPXORD.

Inductive instr :=
(* Moves between general registers, memory and immediates. *)
| MOVrr (w : width) (dst src : gpr)
| MOVrm (w : width) (dst : gpr) (a : addr)
| MOVmr (w : width) (a : addr) (src : gpr)
| MOVrm8 (dst : gpr) (a : addr)
| MOVmr8 (a : addr) (src : gpr)
| MOVmr16 (a : addr) (src : gpr)
| MOVri32 (dst : gpr) (imm : Z)                 (* zero-extends *)
| MOVri64 (dst : gpr) (imm : Z)
| MOVrsi (dst : gpr) (imm : Z)                  (* sign-extended imm32 *)
| MOVmsi (a : addr) (imm : Z)                   (* qword store of a sign-extended imm32 *)
| MOVZXrr8 (dst src : gpr)
| MOVZXrm (word : bool) (dst : gpr) (a : addr)  (* byte or word source *)
| LEA (dst : gpr) (a : addr)
(* Integer arithmetic. *)
| ALUrr (op : alu) (w : width) (dst src : gpr)
| ALUrr8 (op : alu) (dst src : gpr)
| ALUrm (op : alu) (w : width) (dst : gpr) (a : addr)
| ALUri (op : alu) (w : width) (dst : gpr) (imm : Z) (e : immenc)
| ALUmi (op : alu) (w : width) (a : addr) (imm : Z) (e : immenc)
| TESTrr (w : width) (a b : gpr)
| ALUrm8 (op : alu) (dst : gpr) (a : addr)
| TESTrr8 (a b : gpr)
| NOT8 (dst : gpr)
| BTSri (w : width) (dst : gpr) (bit : Z)
| CMPal (imm : Z)
| CMPmi8 (a : addr) (imm : Z)
| TESTri (r : gpr) (imm : Z)                    (* 32-bit *)
| INC (w : width) (r : gpr)
| DEC (w : width) (r : gpr)
| NOT (w : width) (r : gpr)
| SHIFT (to_left : bool) (w : width) (r : gpr) (count : Z)
| SHIFTcl (to_left : bool) (w : width) (r : gpr)
| SHL1 (w : width) (r : gpr)
| SHR1 (w : width) (r : gpr)
| IMUL3 (w : width) (dst src : gpr) (imm : Z) (short : bool)
| CMOV (c : cond) (w : width) (dst src : gpr)
| SETCC (c : cond) (dst : gpr)
(* Stack and control transfer. *)
| PUSH (r : gpr)
| POP (r : gpr)
| CALL (rel : Z)
| RET
| JMP (short : bool) (rel : Z)
| JCC (c : cond) (short : bool) (rel : Z)
(* EVEX.512 instructions on eight qword lanes. [k] is the write mask
   (0 means none) and [zero] selects zeroing instead of merging. *)
| VBIN (op : vbin) (dst k : nat) (zero : bool) (a : nat) (b : vsrc)
| VPBLENDMQ (dst k a b : nat)
| VSHIFT (to_left : bool) (dst src : nat) (count : Z)
| VSHUFI64X2 (dst a b : nat) (imm : Z)
| VINSERTI64X4 (dst src : nat) (a : addr) (imm : Z)
| VEXTRACTI64X4 (a : addr) (src : nat) (imm : Z)
| VMOV (aligned : bool) (dst k : nat) (zero : bool) (src : vsrc)
| VMOVDQU8 (dst k : nat) (zero : bool) (src : vsrc)
| VMOVstore (aligned : bool) (a : addr) (k src : nat)   (* k: write mask, 0 for none *)
| VPBROADCASTQr (dst : nat) (src : gpr)
| VPBROADCASTQm (dst : nat) (a : addr)
| VPCMPEQQ (kd kg a : nat) (b : vsrc)
| VPCMPUQ (kd kg a : nat) (b : vsrc) (pred : Z)
| VPTESTMQ (kd a : nat) (b : vsrc)
| VPTESTMB (kd a b : nat)
| VPMOVQ2M (kd src : nat)
| VPMOVM2B (dst km : nat)
| VPABSB (dst src : nat)
| VPMOVZXWQ (dst : nat) (a : addr)
| VPMOVZXBQ (dst : nat) (a : addr)
| VPGATHERQQ (dst k index : nat) (d : Z)        (* [d + index*1], no base *)
(* Opmask instructions. *)
| KMOVWrk (dst : gpr) (k : nat)
| KMOVQkr (k : nat) (src : gpr)
| KMOVWkr (k : nat) (src : gpr)
| KORTESTW (a b : nat)
| KNOTW (d a : nat)
| KBIN (op : kbin) (d a b : nat)
(* VEX instructions on the low 256 or 128 bits. *)
| VZEROUPPER
| VMOVDQUx (dst : nat) (a : addr)
| VMOVDQUx_store (a : addr) (src : nat)
| VMOVDQUy (dst : nat) (a : addr)
| VMOVDQy_store (aligned : bool) (a : addr) (src : nat)
| VMOVQstore (a : addr) (src : nat)
| VMOVQload (dst : nat) (a : addr)
| VPANDNx (dst a b : nat)
(* Further EVEX.512 forms: byte lanes, a byte broadcast from a general
   register, and qword rotation and ternary logic. *)
| VBINB (op : vbinb) (dst a b : nat)
| VPBROADCASTBr (dst : nat) (src : gpr)
| VPRORQ (dst src : nat) (count : Z)
| VPTERNLOGQ (dst a b : nat) (imm : Z).

(* Which instructions a value may be built from. *)
Definition valid_disp (base : gpr) (d : disp) : bool :=
  match d with
  | NoDisp => negb (lo3 (gpr_num base) =? 5)
  | Disp8 x => fits_signed 8 x
  | Disp32 x => fits_signed 32 x
  end.

Definition valid_addr (a : addr) : bool :=
  match a with
  | Mem base None d => valid_disp base d
  | Mem base (Some (i, _)) d => negb (gpr_eqb i RSP) && valid_disp base d
  | RipRel d => fits_signed 32 d
  end.

Definition zmm_ok (n : nat) : bool := (n <? 32)%nat.
Definition xmm_ok (n : nat) : bool := (n <? 16)%nat.
Definition k_ok (n : nat) : bool := (n <? 8)%nat.

Definition valid_vsrc (allow_bcst : bool) (b : vsrc) : bool :=
  match b with
  | VReg z => zmm_ok z
  | VMem a => valid_addr a
  | VBcst a => allow_bcst && valid_addr a
  end.

Definition valid_imm (e : immenc) (imm : Z) : bool :=
  match e with Imm8 => fits_signed 8 imm | _ => fits_signed 32 imm end.

(* EVEX.z is reserved when EVEX.aaa selects no writemask. *)
Definition zero_mask_ok (k:nat) (zero:bool) := if zero then negb (k =? 0)%nat else true.

Definition valid (i : instr) : bool :=
  match i with
  | MOVrr _ _ _ | MOVZXrr8 _ _ | ALUrr _ _ _ _ | ALUrr8 _ _ _ | TESTrr _ _ _
  | INC _ _ | DEC _ _ | NOT _ _ | NOT8 _ | TESTrr8 _ _ | SHIFTcl _ _ _ | SHL1 _ _ | SHR1 _ _ | CMOV _ _ _ _ | SETCC _ _
  | PUSH _ | POP _ | RET | VZEROUPPER => true
  | MOVrm _ _ a | MOVmr _ a _ | MOVrm8 _ a | MOVmr8 a _ | MOVmr16 a _ | MOVZXrm _ _ a
  | LEA _ a | ALUrm _ _ _ a | ALUrm8 _ _ a => valid_addr a
  | MOVri32 _ imm => fits_unsigned 32 imm
  | MOVri64 _ imm => fits_unsigned 64 imm
  | MOVrsi _ imm => fits_signed 32 imm
  | MOVmsi a imm => valid_addr a && fits_signed 32 imm
  | ALUri _ _ dst imm e =>
      valid_imm e imm && match e with ImmAcc => gpr_eqb dst RAX | _ => true end
  | ALUmi _ _ a imm e =>
      valid_addr a && valid_imm e imm && match e with ImmAcc => false | _ => true end
  | TESTri _ imm => fits_signed 32 imm
  | BTSri _ _ bit | CMPal bit => fits_unsigned 8 bit
  | CMPmi8 a imm => valid_addr a && fits_unsigned 8 imm
  | SHIFT _ _ _ count => fits_unsigned 8 count
  | IMUL3 _ _ _ imm short => if short then fits_signed 8 imm else fits_signed 32 imm
  | CALL rel => fits_signed 32 rel
  | JMP short rel | JCC _ short rel => if short then fits_signed 8 rel else fits_signed 32 rel
  | VBIN _ dst k zero a b =>
      zmm_ok dst && k_ok k && zmm_ok a && valid_vsrc true b && zero_mask_ok k zero
  | VPBLENDMQ dst k a b => zmm_ok dst && k_ok k && zmm_ok a && zmm_ok b
  | VSHIFT _ dst src count => zmm_ok dst && zmm_ok src && fits_unsigned 8 count
  | VSHUFI64X2 dst a b imm => zmm_ok dst && zmm_ok a && zmm_ok b && fits_unsigned 8 imm
  | VINSERTI64X4 dst src a imm =>
      zmm_ok dst && zmm_ok src && valid_addr a && fits_unsigned 1 imm
  | VEXTRACTI64X4 a src imm => zmm_ok src && valid_addr a && fits_unsigned 1 imm
  | VMOV aligned dst k zero src =>
      zmm_ok dst && k_ok k && valid_vsrc false src &&
      (* A register copy uses the aligned opcode and no mask. *)
      match src with VReg _ => aligned && (k =? 0)%nat && negb zero | _ => true end &&
      zero_mask_ok k zero
  | VMOVDQU8 dst k zero src => zmm_ok dst && k_ok k && valid_vsrc false src &&
      zero_mask_ok k zero
  | VMOVstore _ a k src => zmm_ok src && k_ok k && valid_addr a
  | VPBROADCASTQr dst _ => zmm_ok dst
  | VPBROADCASTQm dst a | VPMOVZXWQ dst a | VPMOVZXBQ dst a => zmm_ok dst && valid_addr a
  | VPCMPEQQ kd kg a b => k_ok kd && k_ok kg && zmm_ok a && valid_vsrc true b
  | VPCMPUQ kd kg a b pred =>
      k_ok kd && k_ok kg && zmm_ok a && valid_vsrc true b && fits_unsigned 3 pred
  | VPTESTMQ kd a b => k_ok kd && zmm_ok a && valid_vsrc true b
  | VPTESTMB kd a b => k_ok kd && zmm_ok a && zmm_ok b
  | VPMOVQ2M kd src => k_ok kd && zmm_ok src
  | VPMOVM2B dst km => zmm_ok dst && k_ok km
  | VPABSB dst src => zmm_ok dst && zmm_ok src
  | VPGATHERQQ dst k index d =>
      zmm_ok dst && k_ok k && negb (k =? 0)%nat && zmm_ok index &&
      negb (dst =? index)%nat && fits_signed 32 d
  | KMOVWrk _ k | KMOVWkr k _ | KMOVQkr k _ => k_ok k
  | KORTESTW a b | KNOTW a b => k_ok a && k_ok b
  | KBIN _ d a b => k_ok d && k_ok a && k_ok b
  | VMOVDQUx dst a | VMOVDQUx_store a dst | VMOVDQUy dst a | VMOVQload dst a => xmm_ok dst && valid_addr a
  | VMOVDQy_store _ a src | VMOVQstore a src => xmm_ok src && valid_addr a
  | VPANDNx dst a b => xmm_ok dst && xmm_ok a && xmm_ok b
  | VBINB _ dst a b => zmm_ok dst && zmm_ok a && zmm_ok b
  | VPBROADCASTBr dst _ => zmm_ok dst
  | VPRORQ dst src count => zmm_ok dst && zmm_ok src && fits_unsigned 8 count
  | VPTERNLOGQ dst a b imm => zmm_ok dst && zmm_ok a && zmm_ok b && fits_unsigned 8 imm
  end.

(* The number of bytes an EVEX one-byte displacement is multiplied by. All
   other instructions use the displacement as written. *)
Definition tuple (i : instr) : Z :=
  match i with
  | VBIN _ _ _ _ _ (VBcst _) | VPCMPEQQ _ _ _ (VBcst _) | VPCMPUQ _ _ _ (VBcst _) _
  | VPTESTMQ _ _ (VBcst _) | VPBROADCASTQm _ _ | VPMOVZXBQ _ _ => 8
  | VBIN _ _ _ _ _ _ | VPCMPEQQ _ _ _ _ | VPCMPUQ _ _ _ _ _ | VPTESTMQ _ _ _
  | VMOV _ _ _ _ _ | VMOVDQU8 _ _ _ _ | VMOVstore _ _ _ _ => 64
  | VINSERTI64X4 _ _ _ _ | VEXTRACTI64X4 _ _ _ => 32
  | VPMOVZXWQ _ _ => 16
  | _ => 1
  end.
