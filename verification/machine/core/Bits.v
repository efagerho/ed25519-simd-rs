(* Integer helpers shared by the encoder, the decoder and the step function.
   Every definition here computes; this file contains no proofs. *)
From Coq Require Import ZArith List Bool.
Import ListNotations.
Local Open Scope Z_scope.

Definition b2z (b : bool) : Z := if b then 1 else 0.

(* The low [bits] bits of [x], as a nonnegative integer. *)
Definition trunc (bits x : Z) : Z := x mod 2^bits.
Definition w64 (x : Z) : Z := x mod 2^64.

(* VPMADD52LUQ and VPMADD52HUQ add the selected 52-bit half of an
   unsigned product to a wrapping 64-bit accumulator. *)
Definition madd52 (high : bool) (acc a b : Z) :=
  let mask := Z.ones 52 in
  let product := Z.land a mask * Z.land b mask in
  w64 (acc + if high then Z.shiftr product 52 else Z.land product mask).

(* Qword operations for a single symbolic or concrete lane. The step
   function computes VPADDQ, VPSUBQ and VPMULLQ with these definitions, so
   an evaluator that uses them agrees with the machine by construction. *)
Definition vpaddq a b := w64 (a+b).
Definition vpsubq a b := w64 (a-b).
Definition vpmullq a b := w64 (a*b).
Definition vpsllq a n := w64 (Z.shiftl a (Z.of_nat n)).
Definition vpsrlq a n := Z.shiftr a (Z.of_nat n).

(* The operand and the lane that lane [j] of a qword unpack reads, and that
   lane [j] of a shuffle of 128-bit blocks reads. The operand type is
   generic: the step function selects a lane function, an evaluator a
   register number or a symbolic vector. *)
Definition unpack_source {A} (high : bool) (a b : A) (j : nat) : A * nat :=
  (if Nat.even j then a else b, (2 * (j / 2) + (if high then 1 else 0))%nat).
Definition shuffle_source {A} (a b : A) (imm j : nat) : A * nat :=
  let block := (j / 2)%nat in
  (if (block <? 2)%nat then a else b, (2 * (imm / 4 ^ block mod 4) + j mod 2)%nat).

(* Two's-complement value of the low [bits] bits of [x]. *)
Definition sext (bits x : Z) : Z :=
  let u := x mod 2^bits in if u <? 2^(bits-1) then u else u - 2^bits.

Definition fits_unsigned (bits x : Z) : bool := (0 <=? x) && (x <? 2^bits).
Definition fits_signed (bits x : Z) : bool := (-2^(bits-1) <=? x) && (x <? 2^(bits-1)).

(* Byte [i] of [x], counting from the least significant. *)
Definition byte_of (x i : Z) : Z := (x / 2^(8*i)) mod 256.

(* Little-endian serialization and its inverse. *)
Fixpoint le_bytes (n : nat) (x : Z) : list Z :=
  match n with O => [] | S k => x mod 256 :: le_bytes k (x / 256) end.
Fixpoint le_value (bs : list Z) : Z :=
  match bs with [] => 0 | b :: rest => b + 256 * le_value rest end.

(* A register number splits into the three bits stored in ModRM or SIB and
   the extension bits stored in a REX, VEX or EVEX prefix. *)
Definition lo3 (n : Z) : Z := n mod 8.
Definition bit3 (n : Z) : bool := n / 8 mod 2 =? 1.
Definition bit4 (n : Z) : bool := n / 16 mod 2 =? 1.

Fixpoint prefix_eqb (xs ys : list Z) : bool :=
  match xs, ys with
  | [], _ => true
  | x :: xs', y :: ys' => (x =? y) && prefix_eqb xs' ys'
  | _ :: _, [] => false
  end.

(* Little-endian bit weights. Circuit proofs can supply integer-valued
   digits and prove that each is zero or one. The CPU supplies booleans. *)
Fixpoint pack_bits (n:nat) (digit:nat->Z) : Z :=
  match n with O=>0 | S k=>pack_bits k digit + digit k * 2^Z.of_nat k end.
Definition bits_value n (bit:nat->bool) := pack_bits n (fun j=>b2z (bit j)).

(* VZEROUPPER preserves XMM0–15 and all lanes of ZMM16–31.
   This expression also applies to symbolic lane values. *)
Notation vzeroupper_lane r j zero old :=
  (if Nat.ltb r 16 && Nat.leb 2 j then zero else old) (only parsing).
