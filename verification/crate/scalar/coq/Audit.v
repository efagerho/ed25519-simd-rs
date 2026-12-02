From Coq Require Import List ZArith.
From Machine Require Import sym.assembly.ProgramLayout sym.regions.FlatMemory.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Program.
From Machine Require Import sym.regions.RegionCore.
From Ed25519Simd.Scalar Require Import Program ScalarABI ScalarMemory ScalarSpec.
Import ListNotations. Local Open Scope Z_scope.

Definition layout s := Placement (fun r => if (r =? input)%nat then reg s RSI
  else if (r =? output)%nat then reg s RDI else reg s RSP) (rip s) (load 8 s (reg s RSP)).
Definition policy loc := Policy (between (origin loc output) (origin loc output+320)).
Definition regions loc := [(origin loc input,512);(origin loc output,320);(origin loc stack,8)].
Definition permissions loc raw := RegionAccess.permissions loc raw (regions loc).
Definition call raw := forall s, loaded s (rip s) raw -> valid_placement (layout s) (Z.of_nat (length raw)) ->
  exists k t, RegionAccess.G.run (permissions (layout s) raw) (policy (layout s)) k s = Some t /\
    rip t = load 8 s (reg s RSP) /\ reg t RSP = w64 (reg s RSP + 8) /\
    (forall g, g<>RAX -> g<>RSP -> reg t g = reg s g) /\
    scalar_spec (words s (reg s RSI)) (words t (reg s RDI)).

Record scalar_contract (symbol_bytes : list Z) : Prop := {
 code_matches : image scalar_program = symbol_bytes;
 core_return : call symbol_bytes
}.
Arguments code_matches {symbol_bytes} _.
