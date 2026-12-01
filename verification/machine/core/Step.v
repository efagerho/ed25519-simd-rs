(* Execution of one instruction, and of a number of instructions.

   A step fetches at most fifteen bytes at RIP from the current memory,
   decodes them, and applies the instruction. Code is ordinary memory: a
   store into it changes what a later fetch decodes. A step fails ([None])
   on bytes outside the modeled subset, on a misaligned aligned access, on a
   branch whose flag this model does not know, and on a store the policy
   does not permit. Loads never fail. Intel SDM vol. 2. *)
From Coq Require Import ZArith List Bool.
From Machine.core Require Import Bits State Instr Encode Decode.
Import ListNotations.
Local Open Scope Z_scope.

Definition disp_value (n : Z) (d : disp) : Z :=
  match d with NoDisp => 0 | Disp8 x => x * n | Disp32 x => x end.

(* Effective address. [n] is the instruction's displacement scale and
   [next] the address of the following instruction. *)
Definition ea (s : state) (n next : Z) (a : addr) : Z :=
  match a with
  | Mem base index d =>
      w64 (reg s base
           + match index with Some (i, sc) => reg s i * scale_factor sc | None => 0 end
           + disp_value n d)
  | RipRel d => w64 (next + d)
  end.

(* Result, zero flag and carry flag of a two-operand operation on [bits]
   bits. [b] may be a sign-extended immediate. *)
Definition alu_result (op : alu) (bits a b : Z) : Z * bool * bool :=
  let m := 2^bits in
  match op with
  | Add => let sum := a mod m + b mod m in (sum mod m, sum mod m =? 0, m <=? sum)
  | Sub | Cmp =>
      let x := a mod m in let y := b mod m in
      ((x - y) mod m, (x - y) mod m =? 0, x <? y)
  | And => (Z.land a b mod m, Z.land a b mod m =? 0, false)
  | Or => (Z.lor a b mod m, Z.lor a b mod m =? 0, false)
  | Xor => (Z.lxor a b mod m, Z.lxor a b mod m =? 0, false)
  end.
Definition writes_result (op : alu) : bool := match op with Cmp => false | _ => true end.

Definition condition_flags (c : cond) (zero carry : option bool) : option bool :=
  match c with
  | CondE => zero
  | CondNE => option_map negb zero
  | CondB => carry
  | CondAE => option_map negb carry
  | CondA => match zero, carry with Some z, Some c => Some (negb (z || c)) | _, _ => None end
  end.

(* Specialize the flag table on the architectural state. Decoding a fixed
   condition then reduces directly to the flag that the instruction reads. *)
Definition holds := Eval cbv beta delta [condition_flags] in
 fun (c : cond) (s : state) => condition_flags c (zf s) (cf s).

(* Vector helpers. *)
Definition vload (s : state) (a : Z) (j : nat) : Z := load 8 s (a + 8 * Z.of_nat j).
Definition vbytes (v : nat -> Z) (i : Z) : Z := byte_of (v (Z.to_nat (i / 8))) (i mod 8).
Definition vsrc_value (s : state) (n next : Z) (b : vsrc) : nat -> Z :=
  match b with
  | VReg z => lane s z
  | VMem a => vload s (ea s n next a)
  | VBcst a => fun _ => load 8 s (ea s n next a)
  end.
(* Opmask register zero selects every element. *)
Definition selected (k : nat) (bit : bool) : bool := (k =? 0)%nat || bit.
Definition enabled (s : state) (k j : nat) : bool := selected k (kbit s k j).
(* Aligned EVEX moves suppress alignment faults when all eight qword lanes
   are disabled. Bits above the vector length do not enable memory access. *)
Definition any_qword s k := (k =? 0)%nat || existsb (kbit s k) (seq 0 8).

Definition masked (s : state) (k : nat) (zero : bool) (dst : nat) (f : nat -> Z) (j : nat) : Z :=
  if enabled s k j then f j else if zero then 0 else lane s dst j.

Definition vbin_lane (op : vbin) (old a b : nat -> Z) (j : nat) : Z :=
  match op with
  | VPADDQ => vpaddq (a j) (b j)
  | VPSUBQ => vpsubq (a j) (b j)
  | VPMULLQ => vpmullq (a j) (b j)
  | VPXORQ => Z.lxor (a j) (b j)
  | VPANDQ => Z.land (a j) (b j)
  | VPORQ => Z.lor (a j) (b j)
  | VPMINUQ => Z.min (a j) (b j)
  | VPMADD52LUQ => madd52 false (old j) (a j) (b j)
  | VPMADD52HUQ => madd52 true (old j) (a j) (b j)
  | VPUNPCKLQDQ => let '(source, i) := unpack_source false a b j in source i
  | VPUNPCKHQDQ => let '(source, i) := unpack_source true a b j in source i
  | VPERMT2Q => let i := a j mod 16 in (if i <? 8 then old else b) (Z.to_nat (i mod 8))
  end.

Definition cmp_holds (pred a b : Z) : bool :=
  match pred with
  | 0 => a =? b | 1 => a <? b | 2 => a <=? b | 3 => false
  | 4 => negb (a =? b) | 5 => b <=? a | 6 => b <? a | _ => true
  end.

Definition abs_byte (x : Z) : Z := if x <? 128 then x else 256 - x.
Definition word_of_bytes (f : nat -> Z) : Z := le_value (map f (seq 0 8)).

(* Byte [i] of a register's 64 bytes, and the lanes of a register given
   byte by byte. *)
Definition vbyte (v : nat -> Z) (i : nat) : Z := byte_of (v (i / 8)%nat) (Z.of_nat (i mod 8)).
Definition from_bytes (f : nat -> Z) : nat -> Z := fun j => word_of_bytes (fun i => f (8 * j + i)%nat).

(* Byte [i] of a byte-lane operation. The unpacks and the shuffle work
   within each 128-bit block. *)
Definition vbinb_byte (op : vbinb) (a b : nat -> Z) (i : nat) : Z :=
  let block := (16 * (i / 16))%nat in
  match op with
  | VPSUBB => (vbyte a i - vbyte b i) mod 256
  | VPUNPCKLBW => vbyte (if Nat.even i then a else b) (block + (i mod 16) / 2)
  | VPUNPCKHBW => vbyte (if Nat.even i then a else b) (block + 8 + (i mod 16) / 2)
  | VPSHUFB =>
      let c := vbyte b i in
      if c <? 128 then vbyte a (block + Z.to_nat (c mod 16)) else 0
  | VPXORD => Z.lxor (vbyte a i) (vbyte b i)
  end.

(* Rotation right by [count] mod 64, and three-input bitwise logic: bit [i]
   of the result is bit [4x + 2y + z] of [imm], where [x], [y] and [z] are
   bit [i] of the destination and the two sources. *)
Definition ror64 (x count : Z) : Z :=
  let n := count mod 64 in w64 (Z.lor (Z.shiftr x n) (Z.shiftl x (64 - n))).
Definition ternlog (imm x y z : Z) : Z :=
  bits_value 64 (fun i =>
    Z.testbit imm (4 * b2z (Z.testbit x (Z.of_nat i)) + 2 * b2z (Z.testbit y (Z.of_nat i))
                   + b2z (Z.testbit z (Z.of_nat i)))).

Section Exec.
Variable pol : policy.

(* A masked vector store writes the enabled qword lanes [j .. j+n-1] of [v],
   lane by lane, and nothing else. *)
Fixpoint store_lanes (s : state) (base : Z) (on : nat -> bool) (v : nat -> Z) (j n : nat)
  : option state :=
  match n with
  | O => Some s
  | S m =>
      let next := if on j then store pol s (base + 8 * Z.of_nat j) 8 (byte_of (v j)) else Some s in
      match next with Some t => store_lanes t base on v (S j) m | None => None end
  end.

(* Apply [i]; [next] is the address of the following instruction. *)
Definition exec (i : instr) (next : Z) (s : state) : option state :=
  let n := tuple i in
  let at_ a := ea s n next a in
  let go t := Some (with_pc t next) in
  let flagged t z c := go (set_flags t (Some z) (Some c)) in
  let stored (o : option state) := option_map (fun t => with_pc t next) o in
  let wide w := match w with W64 => 8%nat | W32 => 4%nat end in
  let shift (lft:bool) w r count :=
      let bits := width_bits w in
      let c := count mod bits in
      let a := trunc bits (reg s r) in
      let v := trunc bits (if lft then Z.shiftl a c else Z.shiftr a c) in
      if c =? 0 then go (set_reg s r v)
      else flagged (set_reg s r v) (v =? 0)
                   (if lft then Z.testbit a (bits - c) else Z.testbit a (c - 1)) in
  let push v := let sp := w64 (reg s RSP - 8) in
                option_map (fun t => set_reg t RSP sp) (store pol s sp 8 (byte_of v)) in
  match i with
  | MOVrr w dst src => go (set_reg s dst (trunc (width_bits w) (reg s src)))
  | MOVrm w dst a => go (set_reg s dst (load (wide w) s (at_ a)))
  | MOVmr w a src => stored (store pol s (at_ a) (wide w) (byte_of (reg s src)))
  | MOVrm8 dst a => go (set_low_byte s dst (byte s (at_ a)))
  | MOVmr8 a src => stored (store pol s (at_ a) 1 (fun _ => reg s src mod 256))
  | MOVmr16 a src => stored (store pol s (at_ a) 2 (byte_of (reg s src)))
  | MOVri32 dst imm => go (set_reg s dst (trunc 32 imm))
  | MOVri64 dst imm => go (set_reg s dst (w64 imm))
  | MOVrsi dst imm => go (set_reg s dst (w64 imm))
  | MOVmsi a imm => stored (store pol s (at_ a) 8 (byte_of imm))
  | MOVZXrr8 dst src => go (set_reg s dst (reg s src mod 256))
  | MOVZXrm word dst a => go (set_reg s dst (load (if word then 2 else 1) s (at_ a)))
  | LEA dst a => go (set_reg s dst (at_ a))
  | ALUrr op w dst src =>
      let '(r, z, c) := alu_result op (width_bits w) (reg s dst) (reg s src) in
      flagged (if writes_result op then set_reg s dst r else s) z c
  | ALUrr8 op dst src =>
      let '(r, z, c) := alu_result op 8 (reg s dst) (reg s src) in
      flagged (if writes_result op then set_low_byte s dst r else s) z c
  | ALUrm op w dst a =>
      let '(r, z, c) := alu_result op (width_bits w) (reg s dst) (load (wide w) s (at_ a)) in
      flagged (if writes_result op then set_reg s dst r else s) z c
  | ALUri op w dst imm _ =>
      let '(r, z, c) := alu_result op (width_bits w) (reg s dst) imm in
      flagged (if writes_result op then set_reg s dst r else s) z c
  | ALUmi op w a imm _ =>
      let '(r, z, c) := alu_result op (width_bits w) (load (wide w) s (at_ a)) imm in
      if writes_result op
      then option_map (fun t => with_pc (set_flags t (Some z) (Some c)) next)
                      (store pol s (at_ a) (wide w) (byte_of r))
      else flagged s z c
  | TESTrr w a b =>
      let r := trunc (width_bits w) (Z.land (reg s a) (reg s b)) in flagged s (r =? 0) false
  | ALUrm8 op dst a =>
      let '(r,z,c) := alu_result op 8 (reg s dst) (byte s (at_ a)) in
      flagged (if writes_result op then set_low_byte s dst r else s) z c
  | TESTrr8 a b => flagged s (trunc 8 (Z.land (reg s a) (reg s b)) =? 0) false
  | NOT8 dst => go (set_low_byte s dst (Z.lnot (reg s dst)))
  | BTSri w dst bit =>
      let b := bit mod width_bits w in let old := reg s dst in
      go (set_flags (set_reg s dst (trunc (width_bits w) (Z.setbit old b))) (zf s) (Some (Z.testbit old b)))
  | CMPal imm => let '(_,z,c) := alu_result Cmp 8 (reg s RAX) imm in flagged s z c
  | CMPmi8 a imm => let '(_,z,c) := alu_result Cmp 8 (byte s (at_ a)) imm in flagged s z c
  | TESTri r imm =>
      let v := trunc 32 (Z.land (reg s r) imm) in flagged s (v =? 0) false
  | INC w r =>
      let v := trunc (width_bits w) (reg s r + 1) in go (set_zf (set_reg s r v) (Some (v =? 0)))
  | DEC w r =>
      let v := trunc (width_bits w) (reg s r - 1) in go (set_zf (set_reg s r v) (Some (v =? 0)))
  | NOT w r => go (set_reg s r (trunc (width_bits w) (Z.lnot (reg s r))))
  | SHIFT lft w r count => shift lft w r count
  | SHIFTcl lft w r => shift lft w r (reg s RCX)
  | SHL1 w r => shift true w r 1
  | SHR1 w r =>
      let a := trunc (width_bits w) (reg s r) in
      flagged (set_reg s r (a / 2)) (a / 2 =? 0) (Z.odd a)
  | IMUL3 w dst src imm _ =>
      (* The zero flag is undefined; the carry flag reports signed overflow,
         which this model does not compute. *)
      go (set_flags (set_reg s dst (trunc (width_bits w) (reg s src * imm))) None None)
  | CMOV c w dst src =>
      match holds c s with
      | Some true => go (set_reg s dst (trunc (width_bits w) (reg s src)))
      | Some false => go (set_reg s dst (trunc (width_bits w) (reg s dst)))
      | None => None
      end
  | SETCC c dst =>
      option_map (fun t : bool => with_pc (set_low_byte s dst (b2z t)) next) (holds c s)
  | PUSH r => stored (push (reg s r))
  | POP r =>
      let v := load 8 s (reg s RSP) in
      go (set_reg (set_reg s RSP (w64 (reg s RSP + 8))) r v)
  | CALL rel => option_map (fun t => with_pc t (next + rel)) (push next)
  | RET => Some (with_pc (set_reg s RSP (w64 (reg s RSP + 8))) (load 8 s (reg s RSP)))
  | JMP _ rel => Some (with_pc s (next + rel))
  | JCC c _ rel =>
      option_map (fun t : bool => with_pc s (if t then next + rel else next)) (holds c s)
  | VBIN op dst k zero a b =>
      go (set_vec s dst (masked s k zero dst
            (vbin_lane op (lane s dst) (lane s a) (vsrc_value s n next b))))
  | VPBLENDMQ dst k a b =>
      go (set_vec s dst (fun j => if enabled s k j then lane s b j else lane s a j))
  | VSHIFT lft dst src count =>
      go (set_vec s dst (fun j =>
            if lft then w64 (Z.shiftl (lane s src j) count) else Z.shiftr (lane s src j) count))
  | VSHUFI64X2 dst a b imm =>
      go (set_vec s dst (fun j =>
            let '(source, i) := shuffle_source a b (Z.to_nat imm) j in lane s source i))
  | VINSERTI64X4 dst src a imm =>
      let base := at_ a in
      go (set_vec s dst (fun j =>
            if Bool.eqb (4 <=? j)%nat (imm =? 1) then vload s base (j mod 4)%nat
            else lane s src j))
  | VEXTRACTI64X4 a src imm =>
      stored (store pol s (at_ a) 32
                (vbytes (fun j => lane s src (if imm =? 1 then (4 + j)%nat else j))))
  | VMOV aligned dst k zero src =>
      match src with
      | VReg z => go (set_vec s dst (lane s z))
      | VMem a | VBcst a =>
          let base := at_ a in
          if aligned && negb (base mod 64 =? 0) && any_qword s k then None
          else go (set_vec s dst (masked s k zero dst (vload s base)))
      end
  | VMOVDQU8 dst k zero src =>
      let octet := match src with
        | VReg z => vbyte (lane s z)
        | VMem a | VBcst a => fun i => byte s (at_ a + Z.of_nat i) end in
      go (set_vec s dst (from_bytes (fun i =>
        if enabled s k i then octet i else if zero then 0 else vbyte (lane s dst) i)))
  | VMOVstore aligned a k src =>
      let base := at_ a in
      if aligned && negb (base mod 64 =? 0) && any_qword s k then None
      else if (k =? 0)%nat then stored (store pol s base 64 (vbytes (lane s src)))
      else stored (store_lanes s base (enabled s k) (lane s src) 0 8)
  | VPBROADCASTQr dst src => go (set_vec s dst (fun _ => reg s src))
  | VPBROADCASTQm dst a => let v := load 8 s (at_ a) in go (set_vec s dst (fun _ => v))
  | VPCMPEQQ kd kg a b =>
      let rhs := vsrc_value s n next b in
      go (set_mask s kd (fun j => (j <? 8)%nat && enabled s kg j && (lane s a j =? rhs j)))
  | VPCMPUQ kd kg a b pred =>
      let rhs := vsrc_value s n next b in
      go (set_mask s kd (fun j =>
            (j <? 8)%nat && enabled s kg j && cmp_holds pred (lane s a j) (rhs j)))
  | VPTESTMQ kd a b =>
      let rhs := vsrc_value s n next b in
      go (set_mask s kd (fun j => (j <? 8)%nat && negb (Z.land (lane s a j) (rhs j) =? 0)))
  | VPTESTMB kd a b =>
      go (set_mask s kd (fun j =>
            let octet z := byte_of (lane s z (j / 8)%nat) (Z.of_nat (j mod 8)) in
            (j <? 64)%nat && negb (Z.land (octet a) (octet b) =? 0)))
  | VPMOVQ2M kd src =>
      go (set_mask s kd (fun j => (j <? 8)%nat && Z.testbit (lane s src j) 63))
  | VPMOVM2B dst km =>
      go (set_vec s dst (fun l =>
            word_of_bytes (fun i => if kbit s km (8 * l + i)%nat then 255 else 0)))
  | VPABSB dst src =>
      go (set_vec s dst (fun l =>
            word_of_bytes (fun i => abs_byte (byte_of (lane s src l) (Z.of_nat i)))))
  | VPMOVZXWQ dst a =>
      let base := at_ a in
      go (set_vec s dst (fun j => load 2 s (base + 2 * Z.of_nat j)))
  | VPMOVZXBQ dst a =>
      let base := at_ a in go (set_vec s dst (fun j => byte s (base + Z.of_nat j)))
  | VPGATHERQQ dst k index d =>
      go (set_mask (set_vec s dst (masked s k false dst
                      (fun j => load 8 s (w64 (lane s index j + d)))))
                   k (fun _ => false))
  | KMOVWrk dst k => go (set_reg s dst (bits_value 16 (kbit s k)))
  | KMOVQkr k src => go (set_mask s k (fun j => Z.testbit (reg s src) (Z.of_nat j)))
  | KMOVWkr k src =>
      go (set_mask s k (fun j => (j <? 16)%nat && Z.testbit (reg s src) (Z.of_nat j)))
  | KORTESTW a b =>
      let v := bits_value 16 (fun j => kbit s a j || kbit s b j) in
      flagged s (v =? 0) (v =? 65535)
  | KNOTW d a => go (set_mask s d (fun j => (j <? 16)%nat && negb (kbit s a j)))
  | KBIN op d a b =>
      go (set_mask s d (fun j =>
            (j <? 16)%nat &&
            match op with
            | KAND => kbit s a j && kbit s b j
            | KANDN => negb (kbit s a j) && kbit s b j
            | KOR => kbit s a j || kbit s b j
            | KXNOR => Bool.eqb (kbit s a j) (kbit s b j)
            | KXOR => xorb (kbit s a j) (kbit s b j)
            end))
  | VZEROUPPER =>
      go (State (pc s) (gprs s)
                (fun z j => Bits.vzeroupper_lane z j 0 (vecs s z j))
                (kmasks s) (zf s) (cf s) (mem s))
  | VMOVDQUx dst a => go (set_vec s dst (fun j => if (j <? 2)%nat then vload s (at_ a) j else 0))
  | VMOVDQUx_store a src => stored (store pol s (at_ a) 16 (vbytes (lane s src)))
  | VMOVDQUy dst a =>
      let base := at_ a in
      go (set_vec s dst (fun j => if (j <? 4)%nat then vload s base j else 0))
  | VMOVDQy_store aligned a src =>
      let base := at_ a in
      if aligned && negb (base mod 32 =? 0) then None
      else stored (store pol s base 32 (vbytes (lane s src)))
  | VMOVQstore a src => stored (store pol s (at_ a) 8 (byte_of (lane s src 0)))
  | VMOVQload dst a =>
      let v := load 8 s (at_ a) in
      go (set_vec s dst (fun j => if (j =? 0)%nat then v else 0))
  | VPANDNx dst a b =>
      go (set_vec s dst (fun j =>
            if (j <? 2)%nat then w64 (Z.land (Z.lnot (lane s a j)) (lane s b j)) else 0))
  | VBINB op dst a b => go (set_vec s dst (from_bytes (vbinb_byte op (lane s a) (lane s b))))
  | VPBROADCASTBr dst src => go (set_vec s dst (from_bytes (fun _ => reg s src mod 256)))
  | VPRORQ dst src count => go (set_vec s dst (fun j => ror64 (lane s src j) count))
  | VPTERNLOGQ dst a b imm =>
      go (set_vec s dst (fun j => ternlog imm (lane s dst j) (lane s a j) (lane s b j)))
  end.

(* The bytes an instruction can occupy. *)
Definition window (s : state) : list Z := map (fun i => byte s (rip s + Z.of_nat i)) (seq 0 15).

Definition step (s : state) : option state :=
  match decode (window s) with
  | Some (len, i) => exec i (rip s + Z.of_nat len) s
  | None => None
  end.

Fixpoint run (n : nat) (s : state) : option state :=
  match n with
  | O => Some s
  | S k => match step s with Some t => run k t | None => None end
  end.
End Exec.
