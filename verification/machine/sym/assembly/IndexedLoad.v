From Coq Require Import ZArith List Bool.
From Machine Require sym.assembly.ProgramLayout.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope Z_scope.

(* The two memory addressing forms used here. An optional RAX index uses
   scale one. The constructor separately identifies the LEA with scale two. *)
Record address := Addr { base : nat; indexed : bool; displacement : Z }.
Inductive instruction :=
| LeaTwice (dst index : nat)
| LoadG (dst:nat) (src:address)
| UnpackWords (high:bool) (d a b:nat) | ShuffleWords (d a b imm:nat)
| MovZX (two_bytes : bool) (src : address)
| CopyEaxToR11d | ShrR11d (count : nat)
| And32 (dst : nat) (imm : Z) | XorEax (imm : Z) | OrEaxR11d
| ImulEax (imm : Z) | AddRax (src : address)
| LoadY (dst : nat) (src : address) | LoadZ (dst : nat) (src : address)
| InsertY (dst src_reg : nat) (src : address) (upper : bool).

Definition disp8 n := (-128 <=? n) && (n <? 128).
(* Each instruction is one core instruction; its bytes are the core encoder's.
   [tuple] is the EVEX compressed-displacement scale of the operand. *)
Definition core_addr tuple a :=
  let b := ProgramLayout.gpr_nat (base a) in
  Instr.Mem b (if indexed a then Some (State.RAX, Instr.S1) else None)
            (Encode.disp_for tuple b (displacement a)).
Definition imm_form (dst : nat) (n : Z) : Instr.immenc :=
  if disp8 n then Instr.Imm8 else if (dst =? 0)%nat then Instr.ImmAcc else Instr.Imm32.
Definition core_of ins : list Instr.instr := let g := ProgramLayout.gpr_nat in match ins with
| LeaTwice d i => [Instr.LEA (g d) (Instr.Mem (g d) (Some (g i, Instr.S2)) Instr.NoDisp)]
| LoadG d a => [Instr.MOVrm Instr.W64 (g d) (core_addr 1 a)]
| UnpackWords h d a b => [Instr.VBIN (if h then Instr.VPUNPCKHQDQ else Instr.VPUNPCKLQDQ) d 0 false a (Instr.VReg b)]
| ShuffleWords d a b i => [Instr.VSHUFI64X2 d a b (Z.of_nat i)]
| MovZX two a => [Instr.MOVZXrm two State.RAX (core_addr 1 a)]
| CopyEaxToR11d => [Instr.MOVrr Instr.W32 State.R11 State.RAX]
| ShrR11d n => [Instr.SHIFT false Instr.W32 State.R11 (Z.of_nat n)]
| And32 d n => [Instr.ALUri Instr.And Instr.W32 (g d) n (imm_form d n)]
| XorEax n => [Instr.ALUri Instr.Xor Instr.W32 State.RAX n (imm_form 0 n)]
| OrEaxR11d => [Instr.ALUrr Instr.Or Instr.W32 State.RAX State.R11]
| ImulEax n => [Instr.IMUL3 Instr.W32 State.RAX State.RAX n (disp8 n)]
| AddRax a => [Instr.ALUrm Instr.Add Instr.W64 State.RAX (core_addr 1 a)]
| LoadY d a => [Instr.VMOVDQUy d (core_addr 1 a)]
| LoadZ d a => [Instr.VMOV false d 0 false (Instr.VMem (core_addr 64 a))]
| InsertY d r a hi => [Instr.VINSERTI64X4 d r (core_addr 32 a) (if hi then 1 else 0)]
end.
Definition encode ins := flat_map Encode.encode (core_of ins).

Definition addr_ok a := (base a <? 16)%nat && (-2^31 <=? displacement a) && (displacement a <? 2^31).
Definition valid ins := match ins with
| LeaTwice d i => (d <? 16)%nat && (i <? 16)%nat && negb (Nat.eqb (d mod 8) 5) && negb (Nat.eqb i 4)
| LoadG d a => (d <? 16)%nat && addr_ok a
| UnpackWords h d a b => forallb (fun r=>(r <?32)%nat) [d;a;b]
| ShuffleWords d a b i => forallb (fun r=>(r <?32)%nat) [d;a;b] && (i <? 256)%nat
| MovZX _ a | AddRax a => addr_ok a
| LoadY d a => (d <? 16)%nat && (base a <? 8)%nat && addr_ok a
| LoadZ d a => (d <? 32)%nat && addr_ok a
| InsertY d r a _ => (d <? 32)%nat && (r <? 32)%nat && addr_ok a
| ShrR11d n => (0 <? n)%nat && (n <? 32)%nat
| And32 d n => (d <? 16)%nat && (0 <=? n) && (n <? 2^31)
| ImulEax n | XorEax n => (0 <=? n) && (n <? 2^31)
| _ => true end.
