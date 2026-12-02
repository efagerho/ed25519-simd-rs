From Coq Require Import List ZArith.
From Machine Require Import sym.assembly.Instructions sym.assembly.ProgramLayout.
From Machine.core Require Instr.
Import ListNotations.
Open Scope Z_scope.

(* A block ending names its target by address. It is a terminator that
   still waits for the address of its own end, from which a branch takes
   its displacement. *)
Definition ending := Z -> option Instr.instr.
Definition FallThrough : ending := fun _ => Next.
Definition Return : ending := fun _ => Some Ret.
Definition CallTo (target:Z) : ending := fun next => Some (CallRel32 (target - next)).
Definition JneTo (target:Z) : ending := fun next => Some (JneRel8 (target - next)).
Definition PushFrame : ending := fun _ => Some PushRbp.
Definition PopFrame : ending := fun _ => Some PopRbp.
Definition JeTo (target:Z) : ending := fun next => Some (JeRel8 (target - next)).
Definition JumpTo (short:bool) (target:Z) : ending :=
  fun next => Some ((if short then JmpRel8 else JmpRel32) (target - next)).

Inductive source_section :=
| ScalarBlock (pc:Z) (ops:list Instr.instr) (last:ending)
| VectorBlock (pc:Z) (ops:list instruction) (last:ending)
| LiteralPadding (bytes:list Z).

(* The length of a terminator does not depend on its displacement. *)
Definition assemble_block p pc ops (last:ending) :=
  Code (Block pc ops (last (after p (Block pc ops (last 0))))).

Fixpoint assemble_sections p next_fragment source :=
  match source with
  | [] => []
  | ScalarBlock pc ops last :: rest =>
      assemble_block p pc (map Plain ops) last :: assemble_sections p next_fragment rest
  | VectorBlock pc _ last :: rest =>
      assemble_block p pc [VectorCode next_fragment] last :: assemble_sections p (S next_fragment) rest
  | LiteralPadding bytes :: rest => Padding bytes :: assemble_sections p next_fragment rest
  end.

Definition assemble source :=
  let fragments := flat_map (fun s => match s with VectorBlock _ ops _ => [ops] | _ => [] end) source in
  Program fragments (assemble_sections (Program fragments []) 0%nat source).
