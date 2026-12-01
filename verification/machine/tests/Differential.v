(* One instruction on the core machine from an arbitrary architectural state.

   The differential backend builds the same state on the CPU, executes the
   bytes [encode] returns, and compares every general register, vector lane,
   opmask bit, modeled flag and data byte with one [Step.step]. The step
   fetches and decodes those bytes from memory. [result] lists the entries
   of the observation that the step changed; the runner reconstructs the
   rest from the seed, so each comparison covers the whole state. *)
From Coq Require Import ZArith List Bool.
From Machine.core Require Import Bits State Instr Encode Decode Step.
Import ListNotations.
Open Scope Z_scope.

Definition code_at : Z := 0x10000000.
Definition data_at : Z := 0x20000000.
Definition data_size : nat := 512.

(* Vector lanes and data bytes derived from a seed. The native runner
   computes the same values. Two of three seeds use small or 53-bit lanes so
   that equal operands and IFMA boundaries occur. *)
Definition lane_seed (seed idx : Z) : Z :=
  let v := ((seed + 1) * 0x9E3779B97F4A7C15 + idx * 0xC2B2AE3D27D4EB4F) mod 2^64 in
  match seed mod 3 with 0 => v | 1 => v mod 4 | _ => v mod 2^53 end.
Definition byte_seed (seed i : Z) : Z := ((seed + 7) * 131 + i * 197 + (i * i) mod 251) mod 256.

(* [g] and [k] list the sixteen general registers and eight opmasks.
   [replaced] names one vector register whose lanes are [lanes], for
   instructions that use a vector as addresses. The instruction bytes sit at
   [code_at] and the seeded data at [data_at]; every other byte is zero. *)
Definition initial (seed : Z) (g k : list Z) (z c : bool) (replaced : nat) (lanes : list Z)
           (code : list Z) : state :=
  State code_at (fun r => nth (Z.to_nat (gpr_num r)) g 0)
    (fun zr j => if Nat.eqb zr replaced then nth j lanes 0 else lane_seed seed (Z.of_nat (8 * zr + j)))
    (fun kr j => Z.testbit (nth kr k 0) (Z.of_nat j)) (Some z) (Some c)
    (fun a => if (data_at <=? a) && (a <? data_at + Z.of_nat data_size) then byte_seed seed (a - data_at)
              else if (code_at <=? a) && (a <? code_at + Z.of_nat (length code))
              then nth (Z.to_nat (a - code_at)) code 0 else 0).

Definition flag (o : option bool) : Z := match o with Some true => 1 | Some false => 0 | None => -1 end.
Definition registers := [RAX;RCX;RDX;RBX;RSP;RBP;RSI;RDI;R8;R9;R10;R11;R12;R13;R14;R15].

(* Sixteen registers, 256 lanes, eight 64-bit opmasks, ZF, CF and the data
   bytes, in that order. An unknown flag is reported as -1. *)
Definition observe (s : state) : list Z :=
  map (reg s) registers
  ++ flat_map (fun z => map (lane s z) (seq 0 8)) (seq 0 32)
  ++ map (fun k => bits_value 64 (kbit s k)) (seq 0 8) ++ [flag (zf s); flag (cf s)]
  ++ map (fun i => byte s (data_at + Z.of_nat i)) (seq 0 data_size).

(* Index and new value of each entry that differs. *)
Fixpoint changed (i : Z) (before after : list Z) : list Z :=
  match before, after with
  | b :: bs, a :: rest => (if b =? a then [] else [i; a]) ++ changed (i + 1) bs rest
  | _, _ => []
  end.

(* [-2]: not a valid instruction. [-1]: the model does not step, for example
   on a misaligned aligned move. Otherwise the instruction length, its bytes
   and the changed entries. *)
Definition result (i : instr) (seed : Z) (g k : list Z) (z c : bool) (replaced : nat) (lanes : list Z)
  : list Z :=
  let code := encode i in
  let s := initial seed g k z c replaced lanes code in
  if negb (valid i) then [-2] else
  match step open s with
  | None => [-1]
  | Some t =>
      if rip t =? code_at + Z.of_nat (length code)
      then Z.of_nat (length code) :: code ++ changed 0 (observe s) (observe t) else [-3]
  end.

(* A RIP-relative operand that addresses [data_at + off]. *)
Definition rip_relative (f : Z -> instr) (off : Z) : instr :=
  f (data_at + off - code_at - Z.of_nat (length (encode (f 0)))).
