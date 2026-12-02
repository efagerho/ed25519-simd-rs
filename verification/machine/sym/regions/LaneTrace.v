From Machine.core Require Bits.
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.regions.Lane sym.regions.Blocks sym.assembly.Instructions.
Import ListNotations. Local Open Scope Z_scope.

(* Expose each instruction of an Evaluate event, resolving only the memory
   operand it actually reads. This lets proofs regroup a dynamic trace into
   arithmetic kernels across scalar branches and internal calls. *)
Inductive action :=
| Vector (i:instruction) (address:option pointer)
| LoadCell (r:nat) (a:pointer) | StoreCell (r:nat) (a:pointer)
| Constant (r:nat) (n:Z) | UpperZero.

Definition resolve bases b d :=
  option_map (fun entry => offset (snd entry) d) (find (fun e => Nat.eqb (fst e) b) bases).
Definition vector_action bases (i:instruction) :=
  Vector i (match reads i with (b,d)::_ => resolve bases b d | [] => None end).
Definition actions p e := match e with
  | Evaluate id bases => map (vector_action bases) (fragment_code p id)
  | Read r a => [LoadCell r a] | Write r a => [StoreCell r a]
  | Broadcast r n => [Constant r n] | ClearUpper => [UpperZero] end.
Definition trace p es := flat_map (actions p) es.

Definition perform j s a := match a with
  | Vector i addr =>
    let load (_:nat) (_:Z) := match addr with Some ptr => cells s ptr | None => 0 end in
    Lane (put (registers s) (destination i) (bits load (registers s) i)) (cells s)
  | LoadCell r a => Lane (put (registers s) r (cells s a)) (cells s)
  | StoreCell r a => Lane (registers s) (fun k => if ptr_eq k a then registers s r else cells s k)
  | Constant r n => Lane (put (registers s) r n) (cells s)
  | UpperZero => Lane (fun r => Bits.vzeroupper_lane r j 0 (registers s r)) (cells s)
  end.

Lemma vectors_exact j bases code regs mem :
  fold_left (perform j) (map (vector_action bases) code) (Lane regs mem) =
  Lane (run (lane_load (Lane regs mem) bases) code regs) mem.
Proof.
 revert regs; induction code as [|i tail IH]; intro regs; [reflexivity|].
 cbn [map fold_left run vector_action perform cells registers]; rewrite IH.
 apply (f_equal (fun x => Lane (run (lane_load (Lane regs mem) bases) tail (put regs (destination i) x)) mem)).
 apply bits_reads; [|reflexivity]. intros b d.
 assert (E : forall c, reads i = [c] -> In (b,d) (reads i) ->
   match resolve bases (fst c) (snd c) with Some ptr => mem ptr | None => 0 end =
   lane_load (Lane regs mem) bases b d).
 { intros c -> [->|[]]. unfold resolve, lane_load; cbn [fst snd cells].
   destruct (find _ bases) as [[gpr_number resolved_pointer]|]; reflexivity. }
 destruct i; try contradiction;
 match goal with c : Instr.vsrc |- _ => destruct c as [x|[g [ix|] disp|rel]|m] end;
 try contradiction; exact (E _ eq_refl).
Qed.

Lemma actions_exact p j e s :
  fold_left (perform j) (actions p e) s = lane_effect p j s e.
Proof. destruct e,s; try reflexivity; apply vectors_exact. Qed.

Lemma trace_exact p j es s :
  fold_left (perform j) (trace p es) s = lane_effects p j es s.
Proof.
 revert s; induction es as [|e es IH]; intro s; [reflexivity|].
 unfold trace; cbn [flat_map]; rewrite fold_left_app, actions_exact; apply IH.
Qed.

