From Coq Require Import List ZArith.
From Machine Require Import sym.assembly.ProgramLayout sym.regions.FlatMemory.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Program.
From Machine Require Import sym.regions.RegionCore.
From Ed25519Simd.Pow2 Require Import Program Pow2ABI Pow2Memory Pow2Spec.
Import ListNotations. Local Open Scope Z_scope.

Definition placement s := Placement (fun r => match r with
  | 1%nat => reg s RSI | 2%nat => reg s RDX | 3%nat => reg s RDI
  | 4%nat => reg s RSP - 1928 | _ => 0 end) (rip s) (load 8 s (reg s RSP)).
Definition policy loc := buffers_policy (origin loc output) (origin loc output+640)
  (entry_rsp loc-1936) (entry_rsp loc-8).
Definition regions loc := [(origin loc input_a,320);(origin loc input_b,320);
  (origin loc output,640);(entry_rsp loc-1936,1944)].
Definition permissions loc raw := RegionAccess.permissions loc raw (regions loc).
Definition call raw := forall s, loaded s (rip s) raw -> valid_placement (placement s) (Z.of_nat (length raw)) ->
  checked_routine (permissions (placement s) raw) (policy (placement s)) s (fun t => pow2_spec (words s (reg s RSI))
    (words s (reg s RDX)) (words t (reg s RDI))).

Record pow2_contract (symbol_bytes : list Z) : Prop := {
 code_matches : image pow2_program = symbol_bytes;
 core_return : call symbol_bytes
}.
Arguments code_matches {symbol_bytes} _.
