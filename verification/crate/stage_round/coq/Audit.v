From Coq Require Import List ZArith Bool.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program ByteRanges.
From Machine.core.theory Require Permissions SysV.
From Machine Require Import sym.regions.MemoryGeometry.
From Curve25519 Require Import SignedRadix16.
Module Guard := Machine.core.Access.
Module GuardFacts := Machine.core.theory.Permissions.
Import ListNotations. Local Open Scope Z_scope.

Inductive operand := Odd | Base | Even.
Definition operands := [Odd; Base; Even].
Definition first_row k : nat := match k with Odd => 0 | Base => 20 | Even => 35 end.
Definition columns k : nat := match k with Base => 15 | _ => 20 end.
Definition parity k : Z := match k with Odd => 1 | _ => 0 end.

(* The output holds the two projective key operands around the affine base operand. *)
Definition destination c x := reg c RDI <= x < reg c RDI + 3520.
Definition key_table c lane := load 8 c (reg c RSI + 8 * Z.of_nat lane).
Definition digit_addr c r lane p := reg c r + 64 * Z.of_nat lane + 2 * reg c R9 + p.
Definition digit c r lane p := signed_byte (byte c (digit_addr c r lane p)).
(* Address of the first word of this lane's signed table entry. *)
Definition selected c k lane :=
  match k with
  | Base => reg c RDX + 120 * (136 + digit c RCX lane 0 + 16 * digit c RCX lane 1)
  | _ => key_table c lane + 160 * (8 - digit c R8 lane (parity k))
  end.

Definition source c a n := fits64 a n /\ disjoint (reg c RDI) 3520 a n.
Record placement pc n c : Prop := {
  output_range : fits64 (reg c RDI) 3520;
  output_aligned : reg c RDI mod 64 = 0;
  code_range : source c pc n;
  return_range : source c (reg c RSP) 8;
  return_rsp : reg c RSP + 8 < 2^64;
  pointers_range : source c (reg c RSI) 64;
  key_range : forall lane, (lane < 8)%nat -> source c (key_table c lane) (17*160);
  affine_range : source c (reg c RDX) (273*120);
  digits_range : forall r, r = RCX \/ r = R8 -> source c (reg c r) 512;
  pair_range : 0 <= reg c R9 < 32;
  signed_digits : forall r lane p, (r = RCX \/ r = R8) -> (lane < 8)%nat ->
    0 <= p <= 1 -> -8 <= digit c r lane p < 8
}.

(* Data regions named by the entry registers. Each lane supplies one key
   table through the pointer array. The destination is write-only. *)
Definition lane_sources c j : list (Z*Z) :=
 [(digit_addr c RCX j 0,2);(digit_addr c R8 j 0,2)] ++
 map (fun k=>(selected c k j,8*Z.of_nat(columns k))) operands.
Definition sources c : list (Z*Z) :=
 [(reg c RSI,64);(reg c RSP,8)] ++ flat_map (lane_sources c) (seq 0 8).
Definition access c origin (raw:list Z) :=
 Guard.Permissions (GuardFacts.within origin (Z.of_nat(length raw)))
   (fun x=>existsb (fun '(a,n)=>GuardFacts.within a n x) (sources c)).
Definition policy c := Policy (GuardFacts.within (reg c RDI) 3520).

(* A complete native call on the original core state. Each output qword
   comes from the column and signed table entry selected for its own lane. *)
Definition native (raw:list Z) := forall c,
 loaded c (rip c) raw -> placement (rip c) (Z.of_nat(length raw)) c ->
 exists n t,Guard.run (access c (rip c) raw) (policy c) n c=Some t /\ SysV.returns_to c t /\
 forall k col lane,(col<columns k)%nat -> (lane<8)%nat ->
 load 8 t (reg c RDI+64*Z.of_nat(first_row k+col)+8*Z.of_nat lane)=
 load 8 c (selected c k lane+8*Z.of_nat col).

(* The rows of the three operands tile the 55 output rows. *)
Record stage_contract bs : Prop := {
  output_rows : forall row, (row < 55)%nat ->
    exists k col, (col < columns k)%nat /\ row = (first_row k + col)%nat;
  core_return : native bs
}.
