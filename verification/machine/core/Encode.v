(* Byte encoding of every instruction. Each instruction value has exactly
   one encoding; the decoder accepts a byte string only if this function
   reproduces it. Intel SDM vol. 2, chapters 2 (instruction format) and 3-6. *)
From Coq Require Import ZArith List Bool.
From Machine.core Require Import Bits State Instr.
Import ListNotations.
Local Open Scope Z_scope.

(* The r/m operand of a ModRM byte: a register number or a memory operand.
   A register number above 15 only occurs under an EVEX prefix. *)
Inductive rmop := RmReg (n : Z) | RmMem (a : addr).

(* Extension bits contributed by the r/m operand: B extends the base or the
   register; X extends the index, or supplies bit 4 of an EVEX register. *)
Definition rm_b (rm : rmop) : bool :=
  match rm with
  | RmReg n => bit3 n
  | RmMem (Mem base _ _) => bit3 (gpr_num base)
  | RmMem (RipRel _) => false
  end.
Definition rm_x (rm : rmop) : bool :=
  match rm with
  | RmReg n => bit4 n
  | RmMem (Mem _ (Some (i, _)) _) => bit3 (gpr_num i)
  | RmMem _ => false
  end.

Definition modrm_byte (md reg rm : Z) : Z := 64 * md + 8 * reg + rm.
Definition sib_byte (sc index base : Z) : Z := 64 * sc + 8 * index + base.

Definition disp_mode (d : disp) : Z :=
  match d with NoDisp => 0 | Disp8 _ => 1 | Disp32 _ => 2 end.
Definition disp_bytes (d : disp) : list Z :=
  match d with NoDisp => [] | Disp8 x => [x mod 256] | Disp32 x => le_bytes 4 x end.

(* ModRM, an optional SIB byte and the displacement. RSP and R12 as a base
   need a SIB byte; an index always does. *)
Definition enc_rm (reg3 : Z) (rm : rmop) : list Z :=
  match rm with
  | RmReg n => [modrm_byte 3 reg3 (lo3 n)]
  | RmMem (RipRel d) => modrm_byte 0 reg3 5 :: le_bytes 4 d
  | RmMem (Mem base None d) =>
      let b := lo3 (gpr_num base) in
      if b =? 4 then modrm_byte (disp_mode d) reg3 4 :: sib_byte 0 4 4 :: disp_bytes d
      else modrm_byte (disp_mode d) reg3 b :: disp_bytes d
  | RmMem (Mem base (Some (i, sc)) d) =>
      modrm_byte (disp_mode d) reg3 4
      :: sib_byte (scale_code sc) (lo3 (gpr_num i)) (lo3 (gpr_num base))
      :: disp_bytes d
  end.

(* Legacy encodings. A REX prefix is emitted only when one of its bits is
   set, or when a byte register needs it to select SPL, BPL, SIL or DIL. *)
Definition rex_byte (w r x b : bool) : Z := 0x40 + 8 * b2z w + 4 * b2z r + 2 * b2z x + b2z b.
Definition rex_opt (w r x b force : bool) : list Z :=
  if w || r || x || b || force then [rex_byte w r x b] else [].

Definition legacy (w force : bool) (opc : list Z) (reg : Z) (rm : rmop) (imm : list Z) : list Z :=
  rex_opt w (bit3 reg) (rm_x rm) (rm_b rm) force ++ opc ++ enc_rm (lo3 reg) rm ++ imm.

(* Opcodes that hold a register in their low three bits. *)
Definition opreg (w : bool) (opc : Z) (r : gpr) (imm : list Z) : list Z :=
  rex_opt w false false (bit3 (gpr_num r)) false ++ [opc + lo3 (gpr_num r)] ++ imm.

Definition needs_rex8 (r : gpr) : bool := (4 <=? gpr_num r) && (gpr_num r <? 8).

(* VEX: the two-byte form when it can express the instruction, else three. *)
Definition vex (l : bool) (pp map : Z) (w : bool) (reg vvvv : Z) (rm : rmop) : list Z :=
  let r := bit3 reg in let x := rm_x rm in let b := rm_b rm in
  if negb x && negb b && negb w && (map =? 1)
  then [0xC5; 128 * b2z (negb r) + 8 * (15 - vvvv) + 4 * b2z l + pp]
  else [0xC4; 128 * b2z (negb r) + 64 * b2z (negb x) + 32 * b2z (negb b) + map;
        128 * b2z w + 8 * (15 - vvvv) + 4 * b2z l + pp].
Definition vex_op (l : bool) (pp map : Z) (w : bool) (reg vvvv : Z) (rm : rmop)
           (opc : Z) (imm : list Z) : list Z :=
  vex l pp map w reg vvvv rm ++ [opc] ++ enc_rm (lo3 reg) rm ++ imm.

(* EVEX with 512-bit vector length. [v] is the low four bits of the second
   register operand and [v'] its fifth bit. *)
Definition evex_bytes (r r' x b : bool) (map : Z) (w : bool) (v pp : Z)
           (z : bool) (bc v' : bool) (aaa : Z) : list Z :=
  [0x62;
   128 * b2z (negb r) + 64 * b2z (negb x) + 32 * b2z (negb b) + 16 * b2z (negb r') + map;
   128 * b2z w + 8 * (15 - v) + 4 + pp;
   128 * b2z z + 64 + 16 * b2z bc + 8 * b2z (negb v') + aaa].
Definition evex_op (map pp : Z) (w : bool) (reg vvvv : Z) (rm : rmop)
           (aaa : Z) (z bc : bool) (opc : Z) (imm : list Z) : list Z :=
  evex_bytes (bit3 reg) (bit4 reg) (rm_x rm) (rm_b rm) map w (vvvv mod 16) pp
             z bc (bit4 vvvv) aaa
  ++ [opc] ++ enc_rm (lo3 reg) rm ++ imm.

(* The displacement encoding an assembler chooses for [d]: none when it is
   zero and the base permits, one byte when [d] is a multiple of the tuple
   size [n] and the quotient fits, otherwise four bytes. *)
Definition disp_for (n : Z) (base : gpr) (d : Z) : disp :=
  if (d =? 0) && negb (lo3 (gpr_num base) =? 5) then NoDisp
  else if (d mod n =? 0) && fits_signed 8 (d / n) then Disp8 (d / n)
  else Disp32 d.

Definition wbit (w : width) : bool := match w with W64 => true | W32 => false end.
Definition zn (n : nat) : Z := Z.of_nat n.

Definition vsrc_rm (b : vsrc) : rmop :=
  match b with VReg z => RmReg (zn z) | VMem a | VBcst a => RmMem a end.
Definition vsrc_bcst (b : vsrc) : bool := match b with VBcst _ => true | _ => false end.

(* Opcode map and opcode byte; every entry is EVEX.512.66 with W=1. *)
Definition vbin_code (op : vbin) : Z * Z :=
  match op with
  | VPADDQ => (1, 0xD4) | VPSUBQ => (1, 0xFB) | VPMULLQ => (2, 0x40)
  | VPXORQ => (1, 0xEF) | VPANDQ => (1, 0xDB) | VPORQ => (1, 0xEB)
  | VPMINUQ => (2, 0x3B) | VPMADD52LUQ => (2, 0xB4) | VPMADD52HUQ => (2, 0xB5)
  | VPUNPCKLQDQ => (1, 0x6C) | VPUNPCKHQDQ => (1, 0x6D) | VPERMT2Q => (2, 0x7E)
  end.
(* Opcode map and opcode byte of the EVEX.512.66.W0 byte-lane forms. *)
Definition vbinb_code (op : vbinb) : Z * Z :=
  match op with
  | VPSUBB => (1, 0xF8) | VPUNPCKLBW => (1, 0x60) | VPUNPCKHBW => (1, 0x68) | VPSHUFB => (2, 0x00)
  | VPXORD => (1, 0xEF)
  end.
Definition kbin_code (op : kbin) : Z :=
  match op with KAND => 0x41 | KANDN => 0x42 | KOR => 0x45 | KXNOR => 0x46 | KXOR => 0x47 end.

Definition imm_bytes (e : immenc) (imm : Z) : list Z :=
  match e with Imm8 => [imm mod 256] | _ => le_bytes 4 imm end.

Definition encode (i : instr) : list Z :=
  let g := gpr_num in
  match i with
  | MOVrr w dst src => legacy (wbit w) false [0x89] (g src) (RmReg (g dst)) []
  | MOVrm w dst a => legacy (wbit w) false [0x8B] (g dst) (RmMem a) []
  | MOVmr w a src => legacy (wbit w) false [0x89] (g src) (RmMem a) []
  | MOVrm8 dst a => legacy false (needs_rex8 dst) [0x8A] (g dst) (RmMem a) []
  | MOVmr8 a src => legacy false (needs_rex8 src) [0x88] (g src) (RmMem a) []
  | MOVmr16 a src => 0x66 :: legacy false false [0x89] (g src) (RmMem a) []
  | MOVri32 dst imm => opreg false 0xB8 dst (le_bytes 4 imm)
  | MOVri64 dst imm => opreg true 0xB8 dst (le_bytes 8 imm)
  | MOVrsi dst imm => legacy true false [0xC7] 0 (RmReg (g dst)) (le_bytes 4 imm)
  | MOVmsi a imm => legacy true false [0xC7] 0 (RmMem a) (le_bytes 4 imm)
  | MOVZXrr8 dst src => legacy false (needs_rex8 src) [0x0F; 0xB6] (g dst) (RmReg (g src)) []
  | MOVZXrm word dst a =>
      legacy false false [0x0F; if word then 0xB7 else 0xB6] (g dst) (RmMem a) []
  | LEA dst a => legacy true false [0x8D] (g dst) (RmMem a) []
  | ALUrr op w dst src => legacy (wbit w) false [8 * alu_code op + 1] (g src) (RmReg (g dst)) []
  | ALUrr8 op dst src =>
      legacy false (needs_rex8 dst || needs_rex8 src) [8 * alu_code op] (g src) (RmReg (g dst)) []
  | ALUrm op w dst a => legacy (wbit w) false [8 * alu_code op + 3] (g dst) (RmMem a) []
  | ALUri op w dst imm e =>
      match e with
      | ImmAcc => rex_opt (wbit w) false false false false ++ [8 * alu_code op + 5] ++ le_bytes 4 imm
      | Imm8 => legacy (wbit w) false [0x83] (alu_code op) (RmReg (g dst)) (imm_bytes e imm)
      | Imm32 => legacy (wbit w) false [0x81] (alu_code op) (RmReg (g dst)) (imm_bytes e imm)
      end
  | ALUmi op w a imm e =>
      legacy (wbit w) false [match e with Imm8 => 0x83 | _ => 0x81 end]
             (alu_code op) (RmMem a) (imm_bytes e imm)
  | TESTrr w a b => legacy (wbit w) false [0x85] (g b) (RmReg (g a)) []
  | ALUrm8 op dst a => legacy false (needs_rex8 dst) [8 * alu_code op + 2] (g dst) (RmMem a) []
  | TESTrr8 a b => legacy false (needs_rex8 a || needs_rex8 b) [0x84] (g b) (RmReg (g a)) []
  | NOT8 dst => legacy false (needs_rex8 dst) [0xF6] 2 (RmReg (g dst)) []
  | BTSri w dst bit => legacy (wbit w) false [0x0F;0xBA] 5 (RmReg (g dst)) [bit]
  | CMPal imm => [0x3C;imm]
  | CMPmi8 a imm => legacy false false [0x80] 7 (RmMem a) [imm]
  | TESTri r imm => legacy false false [0xF7] 0 (RmReg (g r)) (le_bytes 4 imm)
  | INC w r => legacy (wbit w) false [0xFF] 0 (RmReg (g r)) []
  | DEC w r => legacy (wbit w) false [0xFF] 1 (RmReg (g r)) []
  | NOT w r => legacy (wbit w) false [0xF7] 2 (RmReg (g r)) []
  | SHIFT lft w r count =>
      legacy (wbit w) false [0xC1] (if lft then 4 else 5) (RmReg (g r)) [count]
  | SHIFTcl lft w r => legacy (wbit w) false [0xD3] (if lft then 4 else 5) (RmReg (g r)) []
  | SHL1 w r => legacy (wbit w) false [0xD1] 4 (RmReg (g r)) []
  | SHR1 w r => legacy (wbit w) false [0xD1] 5 (RmReg (g r)) []
  | IMUL3 w dst src imm short =>
      legacy (wbit w) false [if short then 0x6B else 0x69] (g dst) (RmReg (g src))
             (if short then [imm mod 256] else le_bytes 4 imm)
  | CMOV c w dst src => legacy (wbit w) false [0x0F; 0x40 + cond_code c] (g dst) (RmReg (g src)) []
  | SETCC c dst => legacy false (needs_rex8 dst) [0x0F; 0x90 + cond_code c] 0 (RmReg (g dst)) []
  | PUSH r => opreg false 0x50 r []
  | POP r => opreg false 0x58 r []
  | CALL rel => 0xE8 :: le_bytes 4 rel
  | RET => [0xC3]
  | JMP short rel => if short then [0xEB; rel mod 256] else 0xE9 :: le_bytes 4 rel
  | JCC c short rel =>
      if short then [0x70 + cond_code c; rel mod 256]
      else 0x0F :: (0x80 + cond_code c) :: le_bytes 4 rel
  | VBIN op dst k zero a b =>
      evex_op (fst (vbin_code op)) 1 true (zn dst) (zn a) (vsrc_rm b) (zn k) zero (vsrc_bcst b)
              (snd (vbin_code op)) []
  | VPBLENDMQ dst k a b =>
      evex_op 2 1 true (zn dst) (zn a) (RmReg (zn b)) (zn k) false false 0x64 []
  | VSHIFT lft dst src count =>
      evex_op 1 1 true (if lft then 6 else 2) (zn dst) (RmReg (zn src)) 0 false false 0x73 [count]
  | VSHUFI64X2 dst a b imm =>
      evex_op 3 1 true (zn dst) (zn a) (RmReg (zn b)) 0 false false 0x43 [imm]
  | VINSERTI64X4 dst src a imm =>
      evex_op 3 1 true (zn dst) (zn src) (RmMem a) 0 false false 0x3A [imm]
  | VEXTRACTI64X4 a src imm =>
      evex_op 3 1 true (zn src) 0 (RmMem a) 0 false false 0x3B [imm]
  | VMOV aligned dst k zero src =>
      evex_op 1 (if aligned then 1 else 2) true (zn dst) 0 (vsrc_rm src) (zn k) zero false 0x6F []
  | VMOVDQU8 dst k zero src => evex_op 1 3 false (zn dst) 0 (vsrc_rm src) (zn k) zero false 0x6F []
  | VMOVstore aligned a k src =>
      evex_op 1 (if aligned then 1 else 2) true (zn src) 0 (RmMem a) (zn k) false false 0x7F []
  | VPBROADCASTQr dst src =>
      evex_op 2 1 true (zn dst) 0 (RmReg (g src)) 0 false false 0x7C []
  | VPBROADCASTQm dst a => evex_op 2 1 true (zn dst) 0 (RmMem a) 0 false false 0x59 []
  | VPCMPEQQ kd kg a b =>
      evex_op 2 1 true (zn kd) (zn a) (vsrc_rm b) (zn kg) false (vsrc_bcst b) 0x29 []
  | VPCMPUQ kd kg a b pred =>
      evex_op 3 1 true (zn kd) (zn a) (vsrc_rm b) (zn kg) false (vsrc_bcst b) 0x1E [pred]
  | VPTESTMQ kd a b =>
      evex_op 2 1 true (zn kd) (zn a) (vsrc_rm b) 0 false (vsrc_bcst b) 0x27 []
  | VPTESTMB kd a b => evex_op 2 1 false (zn kd) (zn a) (RmReg (zn b)) 0 false false 0x26 []
  | VPMOVQ2M kd src => evex_op 2 2 true (zn kd) 0 (RmReg (zn src)) 0 false false 0x39 []
  | VPMOVM2B dst km => evex_op 2 2 false (zn dst) 0 (RmReg (zn km)) 0 false false 0x28 []
  | VPABSB dst src => evex_op 2 1 false (zn dst) 0 (RmReg (zn src)) 0 false false 0x1C []
  | VPMOVZXWQ dst a => evex_op 2 1 false (zn dst) 0 (RmMem a) 0 false false 0x34 []
  | VPMOVZXBQ dst a => evex_op 2 1 false (zn dst) 0 (RmMem a) 0 false false 0x32 []
  | VPGATHERQQ dst k index d =>
      (* VSIB with no base: the index register lives in SIB.index, X and V'. *)
      evex_bytes (bit3 (zn dst)) (bit4 (zn dst)) (bit3 (zn index)) false 2 true 0 1
                 false false (bit4 (zn index)) (zn k)
      ++ [0x91; modrm_byte 0 (lo3 (zn dst)) 4; sib_byte 0 (lo3 (zn index)) 5] ++ le_bytes 4 d
  | KMOVWrk dst k => vex_op false 0 1 false (g dst) 0 (RmReg (zn k)) 0x93 []
  | KMOVQkr k src => vex_op false 3 1 true (zn k) 0 (RmReg (g src)) 0x92 []
  | KMOVWkr k src => vex_op false 0 1 false (zn k) 0 (RmReg (g src)) 0x92 []
  | KORTESTW a b => vex_op false 0 1 false (zn a) 0 (RmReg (zn b)) 0x98 []
  | KNOTW d a => vex_op false 0 1 false (zn d) 0 (RmReg (zn a)) 0x44 []
  | KBIN op d a b => vex_op true 0 1 false (zn d) (zn a) (RmReg (zn b)) (kbin_code op) []
  | VZEROUPPER => [0xC5; 0xF8; 0x77]
  | VMOVDQUx dst a => vex_op false 2 1 false (zn dst) 0 (RmMem a) 0x6F []
  | VMOVDQUx_store a src => vex_op false 2 1 false (zn src) 0 (RmMem a) 0x7F []
  | VMOVDQUy dst a => vex_op true 2 1 false (zn dst) 0 (RmMem a) 0x6F []
  | VMOVDQy_store aligned a src =>
      vex_op true (if aligned then 1 else 2) 1 false (zn src) 0 (RmMem a) 0x7F []
  | VMOVQstore a src => vex_op false 1 1 false (zn src) 0 (RmMem a) 0xD6 []
  | VMOVQload dst a => vex_op false 2 1 false (zn dst) 0 (RmMem a) 0x7E []
  | VPANDNx dst a b => vex_op false 1 1 false (zn dst) (zn a) (RmReg (zn b)) 0xDF []
  | VBINB op dst a b =>
      evex_op (fst (vbinb_code op)) 1 false (zn dst) (zn a) (RmReg (zn b)) 0 false false
              (snd (vbinb_code op)) []
  | VPBROADCASTBr dst src => evex_op 2 1 false (zn dst) 0 (RmReg (g src)) 0 false false 0x7A []
  | VPRORQ dst src count => evex_op 1 1 true 0 (zn dst) (RmReg (zn src)) 0 false false 0x72 [count]
  | VPTERNLOGQ dst a b imm =>
      evex_op 3 1 true (zn dst) (zn a) (RmReg (zn b)) 0 false false 0x25 [imm]
  end.

(* Concatenate a checked sequence, passing the actual offset to each encoder. *)
Section Assembly.
Context {op:Type}.
Variable good : Z -> op -> bool.
Variable emit : Z -> op -> list Z.
Fixpoint assemble_at base ops := match ops with
 | [] => Some []
 | x::xs => if good base x then let head:=emit base x in
     option_map (app head) (assemble_at (base+Z.of_nat(length head)) xs) else None end.
End Assembly.
