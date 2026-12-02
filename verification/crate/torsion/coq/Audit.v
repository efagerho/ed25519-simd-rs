From Coq Require Import List ZArith.
From Machine Require Import sym.masks.MaskTrace.
From Machine Require Import sym.masks.MaskPrograms.
From Machine.core Require State Step.
From Machine.sym Require WalkSound.
Import ListNotations.
From Curve25519 Require Import Edwards Torsion group.PrimeField group.Affine group.Representation.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Torsion Require Import Program.
Local Open Scope Z_scope.

(* Rows are 64-byte limb vectors. RDI (7) addresses P, RSI (6) addresses R. *)
Definition inputs (p r : nat -> Z) lane base row :=
  cell (if Nat.eqb base 7 then p else r) row lane.

Definition input_bounds (p r : nat -> Z) := forall i j, (i < 20)%nat -> (j < 8)%nat ->
  0 <= cell p i j < 2^52 /\ ((i < 10 \/ 15 <= i)%nat -> 0 <= cell r i j < 2^52).

(* The full arithmetic decision applies to every bounded input. Its group
   interpretation additionally requires valid extended coordinates and affine R. *)
Definition lane_result mask j q r :=
  let accepted := Z.testbit mask (Z.of_nat j) = true in
  (accepted <-> torsion_check q r) /\
  (forall P R, represents_point true q P -> represents_point true r R ->
     residue (cz r) = 1%fp -> (accepted <-> multiple 8 (plus P (negative R)) = identity)).

(* The 160 qwords of P at RDI or of R at RSI of a core state. *)
Definition core_rows (s : State.state) (b : State.gpr) (k : nat) : Z :=
  State.load 8 s (State.reg s b + 8 * Z.of_nat k).

(* The circuit of every path: its ordered stores stay in the private stack, and its result. *)
Record circuit_facts : Prop := {
  write_footprint : forall pad, (pad<4)%nat -> stack_writes 1032 pad (program_writes 1500 1032 20 code pad);
  run_correct : forall pad p r initial, (pad < 4)%nat -> input_bounds p r ->
    exists mask,
      result (program_tree 1500 1032 20 code pad) (inputs p r) initial = Some mask /\
      0 <= mask < 256 /\
      forall j, (j < 8)%nat -> lane_result mask j (point_values p j) (point_values r j)
}.

Record torsion_contract (symbol_bytes : list Z) : Prop := {
  code_matches : bytes code = symbol_bytes;
  code_valid : well_formed code = true;
  (* On the core machine: the bytes run from their first byte and return the
     mask in RAX, storing only into the 1032 bytes below the stack top. *)
  core_return : forall s0 slide pad,
    WalkSound.placed s0 slide [(0, symbol_bytes)] (fun _ => 20%nat) pad 1032 0 ->
    input_bounds (core_rows s0 State.RDI) (core_rows s0 State.RSI) ->
    exists k c mask,
      WalkSound.Guard.run (WalkSound.permissions s0 slide [(0, symbol_bytes)] (fun _ => 20%nat) 1032)
        (WalkSound.pol s0 1032) k s0 = Some c /\ WalkSound.returned s0 1032 c mask /\
      0 <= mask < 256 /\
      forall j, (j < 8)%nat -> lane_result mask j (point_values (core_rows s0 State.RDI) j)
                                (point_values (core_rows s0 State.RSI) j)
}.
