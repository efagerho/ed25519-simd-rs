(* Architectural state of the modeled x86-64 subset.

   The record stores raw integers. Every read goes through an accessor that
   reduces the stored value to its architectural width, so a value observed
   by an instruction or a theorem is canonical whatever was stored. No
   well-formedness invariant has to be carried alongside a state. *)
From Coq Require Import ZArith List Bool.
From Machine.core Require Import Bits.
Import ListNotations.
Local Open Scope Z_scope.

(* A point update of a register file or a symbolic wire environment. *)
Definition put {A} (s:nat->A) i x j := if Nat.eqb i j then x else s j.

Inductive gpr :=
| RAX | RCX | RDX | RBX | RSP | RBP | RSI | RDI
| R8 | R9 | R10 | R11 | R12 | R13 | R14 | R15.

Definition gpr_num (r : gpr) : Z :=
  match r with
  | RAX => 0 | RCX => 1 | RDX => 2 | RBX => 3 | RSP => 4 | RBP => 5 | RSI => 6 | RDI => 7
  | R8 => 8 | R9 => 9 | R10 => 10 | R11 => 11 | R12 => 12 | R13 => 13 | R14 => 14 | R15 => 15
  end.

Definition gpr_of_num (n : Z) : option gpr :=
  match n with
  | 0 => Some RAX | 1 => Some RCX | 2 => Some RDX | 3 => Some RBX
  | 4 => Some RSP | 5 => Some RBP | 6 => Some RSI | 7 => Some RDI
  | 8 => Some R8 | 9 => Some R9 | 10 => Some R10 | 11 => Some R11
  | 12 => Some R12 | 13 => Some R13 | 14 => Some R14 | 15 => Some R15
  | _ => None
  end.

Definition gpr_eqb (a b : gpr) : bool := gpr_num a =? gpr_num b.

(* ZMM registers are numbered 0..31 and opmask registers 0..7. A vector
   register holds eight qword lanes; an opmask holds up to 64 bits. *)
Record state := State {
  pc : Z;                       (* absolute address of the next instruction *)
  gprs : gpr -> Z;
  vecs : nat -> nat -> Z;       (* register, qword lane *)
  kmasks : nat -> nat -> bool;  (* register, bit *)
  zf : option bool;             (* None: not known to this model *)
  cf : option bool;
  mem : Z -> Z                  (* one byte per address *)
}.

(* Canonical reads. *)
Definition rip (s : state) : Z := w64 (pc s).
Definition reg (s : state) (r : gpr) : Z := w64 (gprs s r).
Definition lane (s : state) (z j : nat) : Z := w64 (vecs s z j).
Definition kbit (s : state) (k j : nat) : bool := (j <? 64)%nat && kmasks s k j.
Definition byte (s : state) (a : Z) : Z := mem s a mod 256.

(* A contiguous image in any byte view. At the architectural boundary
   supply [byte s] so that every observed value has its x86 width. *)
Definition bytes_at (read_byte : Z -> Z) base (data : list Z) : Prop :=
  forall i, (i < length data)%nat -> read_byte (base + Z.of_nat i) = nth i data 0.

(* Unsigned little-endian value of [n] bytes starting at [a]. *)
Fixpoint read_le (n : nat) (read_byte : Z -> Z) (a : Z) : Z :=
  match n with O => 0 | S k => read_byte a + 256 * read_le k read_byte (a + 1) end.
Definition load n s := read_le n (byte s).

(* Updates. *)
Definition with_pc (s : state) (v : Z) : state :=
  State v (gprs s) (vecs s) (kmasks s) (zf s) (cf s) (mem s).
Definition set_reg (s : state) (r : gpr) (v : Z) : state :=
  State (pc s) (fun x => if gpr_eqb x r then v else gprs s x)
        (vecs s) (kmasks s) (zf s) (cf s) (mem s).
Definition set_vec (s : state) (z : nat) (v : nat -> Z) : state :=
  State (pc s) (gprs s) (fun x => if Nat.eqb x z then v else vecs s x)
        (kmasks s) (zf s) (cf s) (mem s).
Definition set_mask (s : state) (k : nat) (v : nat -> bool) : state :=
  State (pc s) (gprs s) (vecs s) (fun x => if Nat.eqb x k then v else kmasks s x)
        (zf s) (cf s) (mem s).
Definition set_flags (s : state) (z c : option bool) : state :=
  State (pc s) (gprs s) (vecs s) (kmasks s) z c (mem s).
Definition set_zf (s : state) (z : option bool) : state := set_flags s z (cf s).

(* Write [n] bytes at [a]; byte [i] of the payload lands at [a+i]. *)
Definition write_mem (m : Z -> Z) (a n : Z) (payload : Z -> Z) : Z -> Z :=
  fun x => if (a <=? x) && (x <? a + n) then payload (x - a) else m x.
Definition with_mem (s : state) (m : Z -> Z) : state :=
  State (pc s) (gprs s) (vecs s) (kmasks s) (zf s) (cf s) m.

(* The low byte of a register changes; the other seven are kept. *)
Definition set_low_byte (s : state) (r : gpr) (v : Z) : state :=
  set_reg s r (reg s r - reg s r mod 256 + v mod 256).

(* An optional memory policy. A store that touches an address outside
   [writable] makes the step fail, so a successful run under a policy never
   wrote outside it, at any prefix. [open] permits every store. *)
Record policy := Policy { writable : Z -> bool }.
Definition open : policy := Policy (fun _ => true).
Definition permitted (p : policy) (a : Z) (n : nat) : bool :=
  forallb (fun i => writable p (a + Z.of_nat i)) (seq 0 n).
Definition store (p : policy) (s : state) (a : Z) (n : nat) (payload : Z -> Z) : option state :=
  if permitted p a n then Some (with_mem s (write_mem (mem s) a (Z.of_nat n) payload))
  else None.

(* Two states are observably equal when every canonical read agrees. Record
   fields are functions, so this is the equality theorems should use. *)
Definition same (s t : state) : Prop :=
  rip s = rip t /\ (forall r, reg s r = reg t r) /\
  (forall z j, lane s z j = lane t z j) /\ (forall k j, kbit s k j = kbit t k j) /\
  zf s = zf t /\ cf s = cf t /\ (forall a, byte s a = byte t a).
