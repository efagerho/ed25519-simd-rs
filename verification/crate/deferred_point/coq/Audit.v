From Coq Require Import List ZArith.
From Machine Require Import sym.regions.Blocks sym.regions.FlatMemory.
From Machine.core Require State.
From Machine.core.theory Require Program.
From Machine Require sym.regions.RegionCore.
From Ed25519Simd Require PointCore.
From Ed25519Simd.CachedAdd Require CachedAddABI.
From Ed25519Simd.Point Require Import Double DoubleBytes Add AddBytes AddPath Frame Concrete.
Import ListNotations. Local Open Scope Z_scope.

(* Routine [k] starts [entry_offset k] bytes into its image. The regions of
   a call are read from the entry state: the frame below RSP, the point at
   RDI, the cached operand at RSI and the image below RIP. *)
Definition entry_offset k := destination k-base_pc k.
Definition located k s := Placement (fun r => match r with
  | 0%nat => State.reg s State.RSP-1288-PointCore.pad s | 1%nat => State.reg s State.RDI
  | 2%nat => State.reg s State.RSI | _ => 0 end)
  (State.rip s-entry_offset k) (State.load 8 s (State.reg s State.RSP)).
Definition operands k loc := match k with Doubling _ => []
  | Addition m => [(origin loc CachedAddABI.cached,CachedAddABI.cache_length (affine m))] end.
Definition mode_registers k s := match k with
  | Addition (Public f a) =>
    State.reg s State.RDX=CachedAddABI.flag_word f /\ State.reg s State.RCX=CachedAddABI.flag_word a
  | _ => True end.
Definition call k := forall s, let loc:=located k s in let gap:=PointCore.pad s in
  Program.loaded s (code_base loc) (image (body k)) -> placement_ok k loc gap -> mode_registers k s ->
  RegionCore.checked_routine (PointCore.permissions loc gap (image (body k)) (operands k loc))
    (PointCore.policy loc gap) s (fun t => buffers_spec k (RegionCore.words s (State.reg s State.RDI))
      (RegionCore.words s (State.reg s State.RSI)) (RegionCore.words t (State.reg s State.RDI))).

Record deferred_point_contract : Prop := {
  doubling_image : image Double.program = DoubleBytes.symbol_bytes /\ valid_program Double.program=true;
  addition_image : image Add.program = AddBytes.symbol_bytes /\ valid_program Add.program=true;
  point_execution : forall k:routine, concrete_contract k;
  core_return : forall k:routine, call k
}.
