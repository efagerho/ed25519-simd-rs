(* Decoding by re-encoding.

   A parser proposes a candidate instruction from the bytes it reads. The
   decoder accepts the candidate only if it is valid and [encode] reproduces
   the consumed bytes exactly. An accepted instruction is therefore correct
   by construction; the parser only has to be complete, which
   [Machine.core.theory.RoundTrip] proves.

   The parser is a tree whose nodes read one byte. A parser of this shape can
   never look past the bytes it consumes, so appending bytes to the input
   cannot change its answer. *)
From Coq Require Import ZArith List Bool.
From Machine.core Require Import Bits State Instr Encode.
Import ListNotations.
Local Open Scope Z_scope.

Inductive ptree (A : Type) : Type :=
| Ret (a : A)
| Fail
| Get (k : Z -> ptree A).
Arguments Ret {A} a.
Arguments Fail {A}.
Arguments Get {A} k.

Fixpoint bind {A B : Type} (p : ptree A) (f : A -> ptree B) : ptree B :=
  match p with
  | Ret a => f a
  | Fail => Fail
  | Get k => Get (fun z => bind (k z) f)
  end.

Fixpoint parse {A : Type} (p : ptree A) (bs : list Z) : option (A * list Z) :=
  match p with
  | Ret a => Some (a, bs)
  | Fail => None
  | Get k => match bs with [] => None | b :: rest => parse (k b) rest end
  end.

Notation "x <- p ;; q" := (bind p (fun x => q))
  (at level 61, p at next level, right associativity).

Definition lift {A : Type} (o : option A) : ptree A :=
  match o with Some a => Ret a | None => Fail end.
Definition guard (b : bool) : ptree unit := if b then Ret tt else Fail.

(* Unsigned little-endian value of the next [n] bytes. *)
Fixpoint le (n : nat) : ptree Z :=
  match n with
  | O => Ret 0
  | S k => Get (fun b => v <- le k ;; Ret (b + 256 * v))
  end.

Definition gpr_at (n : Z) : ptree gpr := lift (gpr_of_num n).
Definition nat_at (n : Z) : ptree nat := if n <? 0 then Fail else Ret (Z.to_nat n).

Definition p_scale (c : Z) : ptree scale :=
  match c with 0 => Ret S1 | 1 => Ret S2 | 2 => Ret S4 | 3 => Ret S8 | _ => Fail end.

Definition p_disp (md : Z) : ptree disp :=
  match md with
  | 0 => Ret NoDisp
  | 1 => Get (fun b => Ret (Disp8 (sext 8 b)))
  | 2 => v <- le 4 ;; Ret (Disp32 (sext 32 v))
  | _ => Fail
  end.

(* ModRM with its SIB byte and displacement. Returns the three-bit reg field
   and the r/m operand. [rb] and [rx] are the prefix extension bits. *)
Definition p_rm (rb rx : bool) : ptree (Z * rmop) :=
  Get (fun m =>
    let md := m / 64 in
    let reg3 := m / 8 mod 8 in
    let rm3 := m mod 8 in
    if md =? 3 then Ret (reg3, RmReg (rm3 + 8 * b2z rb + 16 * b2z rx))
    else if rm3 =? 4 then
      Get (fun sib =>
        let i3 := sib / 8 mod 8 in
        base <- gpr_at (sib mod 8 + 8 * b2z rb) ;;
        sc <- p_scale (sib / 64) ;;
        index <- (if (i3 =? 4) && negb rx then Ret None
                  else i <- gpr_at (i3 + 8 * b2z rx) ;; Ret (Some (i, sc))) ;;
        d <- p_disp md ;;
        Ret (reg3, RmMem (Mem base index d)))
    else if (md =? 0) && (rm3 =? 5) then
      v <- le 4 ;; Ret (reg3, RmMem (RipRel (sext 32 v)))
    else
      base <- gpr_at (rm3 + 8 * b2z rb) ;;
      d <- p_disp md ;;
      Ret (reg3, RmMem (Mem base None d))).

Definition as_gpr (rm : rmop) : ptree gpr :=
  match rm with RmReg n => gpr_at n | RmMem _ => Fail end.
Definition as_nat (rm : rmop) : ptree nat :=
  match rm with RmReg n => nat_at n | RmMem _ => Fail end.
Definition as_mem (rm : rmop) : ptree addr :=
  match rm with RmMem a => Ret a | RmReg _ => Fail end.

Definition alu_at (c : Z) : ptree alu :=
  match c with
  | 0 => Ret Add | 1 => Ret Or | 4 => Ret And | 5 => Ret Sub | 6 => Ret Xor | 7 => Ret Cmp
  | _ => Fail
  end.
Definition cond_at (c : Z) : ptree cond :=
  match c with
  | 2 => Ret CondB | 3 => Ret CondAE | 4 => Ret CondE | 5 => Ret CondNE | 7 => Ret CondA
  | _ => Fail
  end.
Definition wsel (w : bool) : width := if w then W64 else W32.

(* Legacy opcodes, after an optional REX prefix. *)
Definition p_two_byte (w r x b : bool) : ptree instr :=
  Get (fun op =>
    if (0x40 <=? op) && (op <? 0x50) then
      c <- cond_at (op - 0x40) ;; m <- p_rm b x ;;
      dst <- gpr_at (fst m + 8 * b2z r) ;; src <- as_gpr (snd m) ;;
      Ret (CMOV c (wsel w) dst src)
    else if (0x80 <=? op) && (op <? 0x90) then
      c <- cond_at (op - 0x80) ;; v <- le 4 ;; Ret (JCC c false (sext 32 v))
    else if (0x90 <=? op) && (op <? 0xA0) then
      c <- cond_at (op - 0x90) ;; m <- p_rm b x ;; dst <- as_gpr (snd m) ;; Ret (SETCC c dst)
    else match op with
    | 0xBA => m <- p_rm b x ;; dst <- as_gpr (snd m) ;;
        match fst m with 5 => Get (fun bit => Ret (BTSri (wsel w) dst bit)) | _ => Fail end
    | 0xB6 =>
        m <- p_rm b x ;; dst <- gpr_at (fst m + 8 * b2z r) ;;
        match snd m with
        | RmReg n => src <- gpr_at n ;; Ret (MOVZXrr8 dst src)
        | RmMem a => Ret (MOVZXrm false dst a)
        end
    | 0xB7 =>
        m <- p_rm b x ;; dst <- gpr_at (fst m + 8 * b2z r) ;; a <- as_mem (snd m) ;;
        Ret (MOVZXrm true dst a)
    | _ => Fail
    end).

Definition p_legacy (w r x b : bool) (op : Z) : ptree instr :=
  let wd := wsel w in
  let reg_of (m : Z * rmop) := gpr_at (fst m + 8 * b2z r) in
  if (0xB8 <=? op) && (op <? 0xC0) then
    dst <- gpr_at (op - 0xB8 + 8 * b2z b) ;;
    if w then v <- le 8 ;; Ret (MOVri64 dst v) else v <- le 4 ;; Ret (MOVri32 dst v)
  else if (0x50 <=? op) && (op <? 0x58) then
    dst <- gpr_at (op - 0x50 + 8 * b2z b) ;; Ret (PUSH dst)
  else if (0x58 <=? op) && (op <? 0x60) then
    dst <- gpr_at (op - 0x58 + 8 * b2z b) ;; Ret (POP dst)
  else if (0x70 <=? op) && (op <? 0x80) then
    c <- cond_at (op - 0x70) ;; Get (fun v => Ret (JCC c true (sext 8 v)))
  else if (0 <=? op) && (op <? 0x40) && (op mod 8 =? 1) then
    k <- alu_at (op / 8) ;; m <- p_rm b x ;; src <- reg_of m ;; dst <- as_gpr (snd m) ;;
    Ret (ALUrr k wd dst src)
  else if (0 <=? op) && (op <? 0x40) && (op mod 8 =? 0) then
    k <- alu_at (op / 8) ;; m <- p_rm b x ;; src <- reg_of m ;; dst <- as_gpr (snd m) ;;
    Ret (ALUrr8 k dst src)
  else if (0 <=? op) && (op <? 0x40) && (op mod 8 =? 2) then
    k <- alu_at (op / 8) ;; m <- p_rm b x ;; dst <- reg_of m ;; a <- as_mem (snd m) ;;
    Ret (ALUrm8 k dst a)
  else if (0 <=? op) && (op <? 0x40) && (op mod 8 =? 3) then
    k <- alu_at (op / 8) ;; m <- p_rm b x ;; dst <- reg_of m ;; a <- as_mem (snd m) ;;
    Ret (ALUrm k wd dst a)
  else if (0 <=? op) && (op <? 0x40) && (op mod 8 =? 5) then
    k <- alu_at (op / 8) ;; v <- le 4 ;; Ret (ALUri k wd RAX (sext 32 v) ImmAcc)
  else match op with
  | 0x0F => p_two_byte w r x b
  | 0x89 =>
      m <- p_rm b x ;; src <- reg_of m ;;
      match snd m with
      | RmReg n => dst <- gpr_at n ;; Ret (MOVrr wd dst src)
      | RmMem a => Ret (MOVmr wd a src)
      end
  | 0x8B => m <- p_rm b x ;; dst <- reg_of m ;; a <- as_mem (snd m) ;; Ret (MOVrm wd dst a)
  | 0x8A => m <- p_rm b x ;; dst <- reg_of m ;; a <- as_mem (snd m) ;; Ret (MOVrm8 dst a)
  | 0x88 => m <- p_rm b x ;; src <- reg_of m ;; a <- as_mem (snd m) ;; Ret (MOVmr8 a src)
  | 0x8D => m <- p_rm b x ;; dst <- reg_of m ;; a <- as_mem (snd m) ;; Ret (LEA dst a)
  | 0xC7 =>
      m <- p_rm b x ;; v <- le 4 ;;
      match snd m with
      | RmReg n => dst <- gpr_at n ;; Ret (MOVrsi dst (sext 32 v))
      | RmMem a => Ret (MOVmsi a (sext 32 v))
      end
  | 0x83 =>
      m <- p_rm b x ;; k <- alu_at (fst m) ;;
      Get (fun v =>
        match snd m with
        | RmReg n => dst <- gpr_at n ;; Ret (ALUri k wd dst (sext 8 v) Imm8)
        | RmMem a => Ret (ALUmi k wd a (sext 8 v) Imm8)
        end)
  | 0x81 =>
      m <- p_rm b x ;; k <- alu_at (fst m) ;; v <- le 4 ;;
      match snd m with
      | RmReg n => dst <- gpr_at n ;; Ret (ALUri k wd dst (sext 32 v) Imm32)
      | RmMem a => Ret (ALUmi k wd a (sext 32 v) Imm32)
      end
  | 0x3C => Get (fun n => Ret (CMPal n))
  | 0x80 => m <- p_rm b x ;; a <- as_mem (snd m) ;;
      match fst m with 7 => Get (fun n => Ret (CMPmi8 a n)) | _ => Fail end
  | 0x84 => m <- p_rm b x ;; rb <- reg_of m ;; ra <- as_gpr (snd m) ;; Ret (TESTrr8 ra rb)
  | 0xF6 => m <- p_rm b x ;; dst <- as_gpr (snd m) ;;
      match fst m with 2 => Ret (NOT8 dst) | _ => Fail end
  | 0x85 => m <- p_rm b x ;; rb <- reg_of m ;; ra <- as_gpr (snd m) ;; Ret (TESTrr wd ra rb)
  | 0xF7 =>
      m <- p_rm b x ;; dst <- as_gpr (snd m) ;;
      match fst m with
      | 0 => v <- le 4 ;; Ret (TESTri dst (sext 32 v))
      | 2 => Ret (NOT wd dst)
      | _ => Fail
      end
  | 0xFF =>
      m <- p_rm b x ;; dst <- as_gpr (snd m) ;;
      match fst m with 0 => Ret (INC wd dst) | 1 => Ret (DEC wd dst) | _ => Fail end
  | 0xC1 =>
      m <- p_rm b x ;; dst <- as_gpr (snd m) ;;
      Get (fun v =>
        match fst m with
        | 4 => Ret (SHIFT true wd dst v)
        | 5 => Ret (SHIFT false wd dst v)
        | _ => Fail
        end)
  | 0xD3 =>
      m <- p_rm b x ;; dst <- as_gpr (snd m) ;;
      match fst m with
      | 4 => Ret (SHIFTcl true wd dst) | 5 => Ret (SHIFTcl false wd dst) | _ => Fail end
  | 0xD1 =>
      m <- p_rm b x ;; dst <- as_gpr (snd m) ;;
      match fst m with 4 => Ret (SHL1 wd dst) | 5 => Ret (SHR1 wd dst) | _ => Fail end
  | 0x6B =>
      m <- p_rm b x ;; dst <- reg_of m ;; src <- as_gpr (snd m) ;;
      Get (fun v => Ret (IMUL3 wd dst src (sext 8 v) true))
  | 0x69 =>
      m <- p_rm b x ;; dst <- reg_of m ;; src <- as_gpr (snd m) ;; v <- le 4 ;;
      Ret (IMUL3 wd dst src (sext 32 v) false)
  | 0xE8 => v <- le 4 ;; Ret (CALL (sext 32 v))
  | 0xC3 => Ret RET
  | 0xEB => Get (fun v => Ret (JMP true (sext 8 v)))
  | 0xE9 => v <- le 4 ;; Ret (JMP false (sext 32 v))
  | _ => Fail
  end.

(* VEX. The operands are opmask registers, the low sixteen vector registers
   and general registers, depending on the opcode. *)
Definition p_vex (l : bool) (pp map : Z) (w r x b : bool) (vvvv : Z) : ptree instr :=
  Get (fun op =>
    if (map =? 1) && (pp =? 0) && negb l && (op =? 0x77) then Ret VZEROUPPER
    else
      m <- p_rm b x ;;
      let reg := fst m + 8 * b2z r in
      if (map =? 1) && (pp =? 0) && negb l then
        match op with
        | 0x93 => dst <- gpr_at reg ;; k <- as_nat (snd m) ;; Ret (KMOVWrk dst k)
        | 0x92 => k <- nat_at reg ;; src <- as_gpr (snd m) ;; Ret (KMOVWkr k src)
        | 0x98 => a <- nat_at reg ;; c <- as_nat (snd m) ;; Ret (KORTESTW a c)
        | 0x44 => d <- nat_at reg ;; a <- as_nat (snd m) ;; Ret (KNOTW d a)
        | _ => Fail
        end
      else if (map =? 1) && (pp =? 0) && l then
        d <- nat_at reg ;; a <- nat_at vvvv ;; c <- as_nat (snd m) ;;
        match op with
        | 0x41 => Ret (KBIN KAND d a c) | 0x42 => Ret (KBIN KANDN d a c) | 0x45 => Ret (KBIN KOR d a c)
        | 0x46 => Ret (KBIN KXNOR d a c) | 0x47 => Ret (KBIN KXOR d a c)
        | _ => Fail
        end
      else if (map =? 1) && l then
        z <- nat_at reg ;; a <- as_mem (snd m) ;;
        match op, pp with
        | 0x6F, 2 => Ret (VMOVDQUy z a)
        | 0x7F, 2 => Ret (VMOVDQy_store false a z)
        | 0x7F, 1 => Ret (VMOVDQy_store true a z)
        | _, _ => Fail
        end
      else if map =? 1 then
        z <- nat_at reg ;;
        match op, pp with
        | 0x92, 3 => src <- as_gpr (snd m) ;; Ret (KMOVQkr z src)
        | 0x6F, 2 => a <- as_mem (snd m) ;; Ret (VMOVDQUx z a)
        | 0x7F, 2 => a <- as_mem (snd m) ;; Ret (VMOVDQUx_store a z)
        | 0xD6, 1 => a <- as_mem (snd m) ;; Ret (VMOVQstore a z)
        | 0x7E, 2 => a <- as_mem (snd m) ;; Ret (VMOVQload z a)
        | 0xDF, 1 => a <- nat_at vvvv ;; c <- as_nat (snd m) ;; Ret (VPANDNx z a c)
        | _, _ => Fail
        end
      else Fail).

Definition vsrc_of (bc : bool) (rm : rmop) : ptree vsrc :=
  match rm with
  | RmReg n => z <- nat_at n ;; Ret (VReg z)
  | RmMem a => Ret (if bc then VBcst a else VMem a)
  end.

Definition vbin_at (map op : Z) : option vbin :=
  match map, op with
  | 1, 0xD4 => Some VPADDQ | 1, 0xFB => Some VPSUBQ | 2, 0x40 => Some VPMULLQ
  | 1, 0xEF => Some VPXORQ | 1, 0xDB => Some VPANDQ | 1, 0xEB => Some VPORQ
  | 2, 0x3B => Some VPMINUQ | 2, 0xB4 => Some VPMADD52LUQ | 2, 0xB5 => Some VPMADD52HUQ
  | 1, 0x6C => Some VPUNPCKLQDQ | 1, 0x6D => Some VPUNPCKHQDQ | 2, 0x7E => Some VPERMT2Q
  | _, _ => None
  end.

(* EVEX, after the three payload bytes have been split into fields. *)
Definition p_evex (r r' x b : bool) (map : Z) (w : bool) (v pp : Z)
           (z bc v' : bool) (aaa : Z) : ptree instr :=
  Get (fun op =>
    if (map =? 2) && (pp =? 1) && w && (op =? 0x91) then
      (* VSIB gather: ModRM, SIB and a four-byte displacement. *)
      Get (fun m => Get (fun sib =>
        d <- le 4 ;;
        dst <- nat_at (m / 8 mod 8 + 8 * b2z r + 16 * b2z r') ;;
        index <- nat_at (sib / 8 mod 8 + 8 * b2z x + 16 * b2z v') ;;
        k <- nat_at aaa ;;
        Ret (VPGATHERQQ dst k index (sext 32 d))))
    else
      m <- p_rm b x ;;
      reg <- nat_at (fst m + 8 * b2z r + 16 * b2z r') ;;
      vv <- nat_at (v + 16 * b2z v') ;;
      k <- nat_at aaa ;;
      let rm := snd m in
      match vbin_at map op with
      | Some o =>
          if (pp =? 1) && w then src <- vsrc_of bc rm ;; Ret (VBIN o reg k z vv src)
          else if (pp =? 1) && (map =? 1) && (op =? 0xEF) then c <- as_nat rm ;; Ret (VBINB VPXORD reg vv c)
          else Fail
      | None =>
        if (pp =? 1) && w then
          match map, op with
          | 2, 0x64 => c <- as_nat rm ;; Ret (VPBLENDMQ reg k vv c)
          | 1, 0x73 =>
              src <- as_nat rm ;;
              Get (fun n =>
                match fst m with
                | 6 => Ret (VSHIFT true vv src n)
                | 2 => Ret (VSHIFT false vv src n)
                | _ => Fail
                end)
          | 3, 0x43 => c <- as_nat rm ;; Get (fun n => Ret (VSHUFI64X2 reg vv c n))
          | 3, 0x3A => a <- as_mem rm ;; Get (fun n => Ret (VINSERTI64X4 reg vv a n))
          | 3, 0x3B => a <- as_mem rm ;; Get (fun n => Ret (VEXTRACTI64X4 a reg n))
          | 1, 0x6F => src <- vsrc_of false rm ;; Ret (VMOV true reg k z src)
          | 1, 0x7F => a <- as_mem rm ;; Ret (VMOVstore true a k reg)
          | 2, 0x7C => src <- as_gpr rm ;; Ret (VPBROADCASTQr reg src)
          | 2, 0x59 => a <- as_mem rm ;; Ret (VPBROADCASTQm reg a)
          | 2, 0x29 => src <- vsrc_of bc rm ;; Ret (VPCMPEQQ reg k vv src)
          | 3, 0x1E => src <- vsrc_of bc rm ;; Get (fun n => Ret (VPCMPUQ reg k vv src n))
          | 2, 0x27 => src <- vsrc_of bc rm ;; Ret (VPTESTMQ reg vv src)
          | 1, 0x72 =>
              src <- as_nat rm ;;
              Get (fun n => match fst m with 0 => Ret (VPRORQ vv src n) | _ => Fail end)
          | 3, 0x25 => c <- as_nat rm ;; Get (fun n => Ret (VPTERNLOGQ reg vv c n))
          | _, _ => Fail
          end
        else if (pp =? 2) && w then
          match map, op with
          | 1, 0x6F => src <- vsrc_of false rm ;; Ret (VMOV false reg k z src)
          | 1, 0x7F => a <- as_mem rm ;; Ret (VMOVstore false a k reg)
          | 2, 0x39 => src <- as_nat rm ;; Ret (VPMOVQ2M reg src)
          | _, _ => Fail
          end
        else if (pp =? 1) && negb w then
          match map, op with
          | 2, 0x26 => c <- as_nat rm ;; Ret (VPTESTMB reg vv c)
          | 2, 0x1C => src <- as_nat rm ;; Ret (VPABSB reg src)
          | 2, 0x34 => a <- as_mem rm ;; Ret (VPMOVZXWQ reg a)
          | 2, 0x32 => a <- as_mem rm ;; Ret (VPMOVZXBQ reg a)
          | 1, 0xF8 => c <- as_nat rm ;; Ret (VBINB VPSUBB reg vv c)
          | 1, 0x60 => c <- as_nat rm ;; Ret (VBINB VPUNPCKLBW reg vv c)
          | 1, 0x68 => c <- as_nat rm ;; Ret (VBINB VPUNPCKHBW reg vv c)
          | 2, 0x00 => c <- as_nat rm ;; Ret (VBINB VPSHUFB reg vv c)
          | 2, 0x7A => src <- as_gpr rm ;; Ret (VPBROADCASTBr reg src)
          | _, _ => Fail
          end
        else if (pp =? 3) && negb w && (map =? 1) && (op =? 0x6F) then
          src <- vsrc_of false rm ;; Ret (VMOVDQU8 reg k z src)
        else if (pp =? 2) && negb w then
          match map, op with
          | 2, 0x28 => km <- as_nat rm ;; Ret (VPMOVM2B reg km)
          | _, _ => Fail
          end
        else Fail
      end).

Definition top (b : Z) : bool := b / 128 mod 2 =? 1.

Definition p_word_store (r x b : bool) (op : Z) : ptree instr :=
  if op =? 0x89 then
    m <- p_rm b x ;; src <- gpr_at (fst m + 8 * b2z r) ;; a <- as_mem (snd m) ;; Ret (MOVmr16 a src)
  else Fail.

Definition candidate : ptree instr :=
  Get (fun b0 =>
    if b0 =? 0x62 then
      Get (fun p0 => Get (fun p1 => Get (fun p2 =>
        p_evex (negb (top p0)) (negb (p0 / 16 mod 2 =? 1))
               (negb (p0 / 64 mod 2 =? 1)) (negb (p0 / 32 mod 2 =? 1))
               (p0 mod 16) (top p1) (15 - p1 / 8 mod 16) (p1 mod 4)
               (top p2) (p2 / 16 mod 2 =? 1) (negb (p2 / 8 mod 2 =? 1)) (p2 mod 8))))
    else if b0 =? 0xC5 then
      Get (fun p =>
        p_vex (p / 4 mod 2 =? 1) (p mod 4) 1 false (negb (top p)) false false
              (15 - p / 8 mod 16))
    else if b0 =? 0xC4 then
      Get (fun p0 => Get (fun p1 =>
        p_vex (p1 / 4 mod 2 =? 1) (p1 mod 4) (p0 mod 32) (top p1)
              (negb (top p0)) (negb (p0 / 64 mod 2 =? 1)) (negb (p0 / 32 mod 2 =? 1))
              (15 - p1 / 8 mod 16)))
    else if b0 =? 0x66 then
      Get (fun p => if (0x40 <=? p) && (p <? 0x48) then
        Get (p_word_store (p / 4 mod 2 =? 1) (p / 2 mod 2 =? 1) (p mod 2 =? 1))
        else p_word_store false false false p)
    else if (0x40 <=? b0) && (b0 <? 0x50) then
      Get (fun op =>
        p_legacy (b0 / 8 mod 2 =? 1) (b0 / 4 mod 2 =? 1) (b0 / 2 mod 2 =? 1) (b0 mod 2 =? 1) op)
    else p_legacy false false false false b0).

(* The length of the instruction and the instruction itself. *)
Definition decode (bs : list Z) : option (nat * instr) :=
  match parse candidate bs with
  | Some (i, _) =>
      let e := encode i in
      if valid i && prefix_eqb e bs then Some (length e, i) else None
  | None => None
  end.
