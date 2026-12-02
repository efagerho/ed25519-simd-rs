From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.ProgramLayout.
From Machine Require sym.regions.Blocks.
From Machine.core Require State Instr Encode Step.
From Machine Require tests.Control tests.Mixed tests.Prologue tests.Aligned.
Import ListNotations.
Open Scope Z_scope.

(* For coverage, distinguish opcode, encoded length, GPR and address base,
   displacement sign (including zero), and branch direction. ZMM indices and
   immediate values share a form. Vector fragments have their own row tests. *)
Definition form := (Instr.instr * nat)%type.
Definition address_form n (a : Instr.addr) := match a with
  | Instr.Mem base index d => Instr.Mem base index (Instr.Disp32 (Z.sgn (Step.disp_value n d)))
  | Instr.RipRel d => Instr.RipRel (Z.sgn d) end.
Definition normalize (i : Instr.instr) :=
  match i with
  | Instr.MOVri32 r _ => Instr.MOVri32 r 0
  | Instr.MOVri64 r _ => Instr.MOVri64 r 0
  | Instr.MOVrsi r _ => Instr.MOVrsi r 0
  | Instr.VPBROADCASTQr _ r => Instr.VPBROADCASTQr 0 r
  | Instr.ALUri op w r _ e => Instr.ALUri op w r 0 e
  | Instr.LEA dst a => Instr.LEA dst (address_form 1 a)
  | Instr.TESTri r _ => Instr.TESTri r 0
  | Instr.VMOV aligned _ k zero (Instr.VMem a) => Instr.VMOV aligned 0 k zero (Instr.VMem (address_form 64 a))
  | Instr.VMOVstore aligned a k _ => Instr.VMOVstore aligned (address_form 64 a) k 0
  | Instr.CALL d => Instr.CALL (Z.sgn d)
  | Instr.JMP short d => Instr.JMP short (Z.sgn d)
  | Instr.JCC c short d => Instr.JCC c short (Z.sgn d)
  | _ => i
  end.

Definition instr_form (i : Instr.instr) : form := (normalize i, length (Encode.encode i)).
Definition op_forms op : list form :=
  match op with
  | VectorCode _ => []
  | Plain i => [instr_form i]
  end.
Definition exit_forms (e : option Instr.instr) : list form :=
  match e with Some i => [instr_form i] | None => [] end.

Definition block_forms (b : block) := flat_map op_forms (body b) ++ exit_forms (terminator b).
Definition caller_forms p := flat_map (fun section =>
  match section with Code b => block_forms b | Padding _ => [] end) (sections p).

(* Count forms only in blocks reached and successfully executed by a probe
   on its default inputs. Stop collecting when control returns to its caller. *)
Fixpoint exercised fuel p l c : list form :=
  match fuel, Blocks.rip c with
  | S n, Blocks.At pc =>
      match lookup (sections p) pc with
      | Some b =>
          match Blocks.block_control p l b c with
          | Some (next, _) => block_forms b ++ exercised n p l next
          | None => [] end
      | None => [] end
  | _, _ => []
  end.

Definition form_eq_dec (a b : form) : {a = b} + {a <> b}.
Proof. unfold form. repeat decide equality. Defined.

Definition native_forms := Eval vm_compute in nodup form_eq_dec (
  flat_map (fun n => exercised 12 Control.flag_probe Control.probe_layout (Control.flag_entry n)) Control.counts ++
  flat_map (fun n => exercised 8 Control.branch_probe Control.probe_layout (Control.probe_entry n)) Control.counts ++
  flat_map (fun n => exercised 10 Mixed.mixed_probe Mixed.mixed_layout (Mixed.entry n)) Mixed.seeds ++
  exercised 1 Prologue.prologue_probe Prologue.prologue_layout Prologue.entry ++
  flat_map (fun n => exercised 8 Aligned.aligned_probe Aligned.aligned_layout (Aligned.entry n)) Aligned.seeds).

Definition uncovered_caller_forms p :=
  filter (fun f => if in_dec form_eq_dec f native_forms then false else true) (caller_forms p).
