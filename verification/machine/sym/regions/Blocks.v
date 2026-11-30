From Machine.core Require Bits.
From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.Instructions.
From Machine Require sym.assembly.ProgramLayout sym.regions.MachineState.
Import ListNotations.
Open Scope Z_scope.

(* Keep the layout and state definitions available through Machine.sym.regions.Blocks. *)
Include ProgramLayout.
Include MachineState.

(* Vector values never influence the supported scalar branches. A block can
   therefore compute the next PC and the ordered vector effects separately. *)
Inductive effect :=
| Read (dst : nat) (a : pointer) | Write (src : nat) (a : pointer)
| Broadcast (dst : nat) (n : Z) | ClearUpper
| Evaluate (fragment : nat) (bases : list (nat * pointer)).
(* Transfer events are produced together with the state transition. *)
Inductive event := DataOp (e : effect) | Push (a : pointer) (target : pc) | Pop (a : pointer) (target : pc).
Definition data_effects := flat_map (fun e => match e with DataOp op => [op] | _ => [] end).
Definition update_slots (m : pointer -> option pc) e :=
 match e with Push a t => fun k => if ptr_eq k a then Some t else m k | _ => m end.

Definition capture c bases := flat_map (fun b => match pointer_at c b 0 with
 | Some a => [(b,a)] | None => [] end) bases.

Definition exec_op p l c op : option (control * list effect) :=
 match op with
 | Mov32 d n => Some (set_gpr c d (Int (n mod 2^32)), [])
 | MovAbsRax n | MovRaxImm32 n => Some (set_gpr c 0 (Int (n mod 2^64)), [])
 | BroadcastRax d => match gpr c 0%nat with Int n => Some (c,[Broadcast d n]) | _ => None end
 | Lea dst base d => match pointer_at c (Z.to_nat (State.gpr_num base)) d with
   | Some a => Some (set_gpr c (Z.to_nat (State.gpr_num dst)) (Ptr a),[]) | None => None end
 | AdjustRsp sub n => match pointer_at c 4 (if sub then -n else n) with
   | Some a => Some (Control (rip c) (put (gpr c) 4 (Ptr a)) None (return_memory c),[])
   | None => None end
 | Test32 r mask => match gpr c r with
   | Int n => Some (Control (rip c) (gpr c) (Some (Z.land (n mod 2^32) mask =? 0)) (return_memory c),[])
   | _ => None end
 | Cmp32Imm8 r imm => match gpr c r with
   | Int n => Some (Control (rip c) (gpr c) (Some (n mod 2^32 =? imm mod 2^32)) (return_memory c),[])
   | _ => None end
 | Dec32 dst => let r := Z.to_nat (State.gpr_num dst) in match gpr c r with
   | Int n => let v := (n-1) mod 2^32 in
     Some (Control (rip c) (put (gpr c) r (Int v)) (Some (v =? 0)) (return_memory c),[])
   | _ => None end
 | LoadZmm r b d => match pointer_at c b d with
   | Some a => if vector_ok l a false then Some (c,[Read r a]) else None | None => None end
 | StoreZmm r b d => match pointer_at c b d with
   | Some a => if vector_ok l a true then Some (c,[Write r a]) else None | None => None end
 | VectorCode id => match lookup_fragment p id with
   | None => None
   | Some code => let loads := load_operands code in
   if forallb (fun bd => match pointer_at c (fst bd) (snd bd) with
        | Some a => vector_ok l a false | None => false end) loads then
     Some (c,[Evaluate id (capture c (nodup Nat.eq_dec (map fst loads)))]) else None end
 | ZeroUpper => Some (c,[ClearUpper])
 | MovReg d s => Some (set_gpr c d (gpr c s),[])
 (* Pointer alignment uses a region whose physical origin is 64-byte aligned.
    Consumers must prove that placement condition; double4's scratch origin is
    the aligned frame base. Alignment changes flags, which are not consumed. *)
 | AlignRsp64 => match pointer_at c 4 0 with
   | Some (r,n) => Some (Control (rip c) (put (gpr c) 4 (Ptr (r,n-n mod 64)))
                           None (return_memory c),[])
   | None => None end
 end.

(* Use the same instruction traversal for plain effects and for effects
   annotated with their instruction address. *)
Fixpoint walk_ops {P A} (emit:P -> list effect -> list A) (next:P -> operation -> P)
 p l c pos ops : option (control * list A) := match ops with
 | [] => Some (c,[])
 | op::rest => match exec_op p l c op with
   | Some (mid,own) => option_map (fun '(last,tail) => (last,emit pos own ++ tail))
       (walk_ops emit next p l mid (next pos op) rest)
   | None => None end end.
Definition exec_body p l c := walk_ops (fun _ es => es) (fun _ _ => tt) p l c tt.
Lemma exec_cons p l c op rest : exec_body p l c (op::rest) =
 match exec_op p l c op with
 | Some (mid,own) => option_map (fun '(last,tail) => (last,own++tail)) (exec_body p l mid rest)
 | None => None end.
Proof. reflexivity. Qed.

(* Intel SDM vol. 2, CALL (near rel32), Jcc (JNE rel8) and RET (near).
   The signed displacement is relative to the end of the instruction.
   https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html *)
Definition transfer_recorded l c next e : option (control * list event) :=
 let finish t regs es :=
   Some (Control t regs (zf c) (fold_left update_slots es (return_memory c)), es) in
 let jump t := finish t (gpr c) [] in
 match e with
 | Next => jump (At next)
 | JmpRel8 d | JmpRel32 d => jump (At (next+d))
 | JeRel8 d => match zf c with
      | Some zero => jump (At (if zero then next+d else next)) | None => None end
 | JneRel8 d => match zf c with
      | Some zero => jump (At (if zero then next else next+d)) | None => None end
 | CallRel32 d => match pointer_at c 4 (-8) with
   | Some a => if return_ok l a then
     finish (At (next+d)) (put (gpr c) 4 (Ptr a)) [Push a (At next)] else None
   | None => None end
 | PushRbp => match pointer_at c 4 (-8), gpr c 5%nat with
   | Some a, Int n => if return_ok l a then
       finish (At next) (put (gpr c) 4 (Ptr a)) [Push a (SavedWord (stack_word n))]
       else None
   | _,_ => None end
 | PopRbp => match pointer_at c 4 0 with
   | Some a => if return_ok l a then match return_memory c a with
     | Some (SavedWord n) => finish (At next)
         (put (put (gpr c) 4 (Ptr (offset a 8))) 5 (Int (stack_word n)))
         [Pop a (SavedWord n)]
     | _ => None end else None
   | None => None end
 | Ret => match pointer_at c 4 0 with
   | Some a => if return_ok l a then match return_memory c a with
     | Some t => finish t (put (gpr c) 4 (Ptr (offset a 8))) [Pop a t]
     | None => None end else None | None => None end
 end.
Definition transfer l c next e := option_map fst (transfer_recorded l c next e).

(* Compute a block once. Both projections use the same body, branch, and
   stack transfer, including the events produced by CALL and RET. *)
Definition finish_block {A} p l b (out:option (control * list A)) := match out with
 | Some (mid, ops) => match transfer_recorded l mid (after p b) (terminator b) with
   | Some (last, stack) => Some (last, ops, stack)
   | None => None end
 | None => None end.
Definition run_block p l b c := finish_block p l b (exec_body p l c (body b)).
Definition block_control p l b c := option_map fst (run_block p l b c).
Lemma block_control_view p l b c : block_control p l b c =
 match exec_body p l c (body b) with
 | Some (mid, ops) => option_map (fun last => (last, ops)) (transfer l mid (after p b) (terminator b))
 | None => None end.
Proof.
 unfold block_control, run_block, finish_block, transfer. destruct (exec_body _ _ _ _) as [[mid ops]|];[|reflexivity].
 destruct (transfer_recorded _ _ _ _) as [[last stack]|];reflexivity.
Qed.

Definition at_block {A} p (c:control) (f:Z -> ProgramLayout.block -> option A) := match rip c with
 | At n => match lookup (sections p) n with Some b => f n b | None => None end
 | _ => None end.
Definition dispatch p l c := at_block p c (fun _ b => block_control p l b c).
Definition dispatch_recorded p l c := at_block p c (fun _ b =>
 option_map (fun '(last,ops,stack) => (last,map DataOp ops ++ stack)) (run_block p l b c)).

Definition apply_effect p s e := match e with
 | Read r a => register_write s r (memory s a)
 | Write r a => Data (zmm s) (fun k => if ptr_eq k a then fun j => zmm s j r else memory s k)
 | Broadcast r n => register_write s r (fun _ => n)
 | ClearUpper => Data (fun j r => Bits.vzeroupper_lane r j 0 (zmm s j r)) (memory s)
 | Evaluate id bases => Data (fun j => run (effective_load s bases j) (fragment_code p id) (zmm s j)) (memory s)
 end.
Definition effects p es s := fold_left (apply_effect p) es s.

Definition apply_result p d (result : option (control * list effect)) : option state :=
 match result with Some (c,es) => Some (c,effects p es d) | None => None end.
Definition step p l (s:state) := apply_result p (snd s) (dispatch p l (fst s)).
Inductive reaches p l : state -> state -> Prop :=
| here s : reaches p l s s
| more s t u : step p l s = Some t -> reaches p l t u -> reaches p l s u.
Definition returns p l s t := reaches p l s t /\ rip (fst t) = Caller.

(* A bounded search constructs a finite execution witness. Fuel is absent
   from the architectural step relation and from the return contract. *)
Fixpoint walk {A} (advance : control -> option (control * list A)) fuel c :=
 match rip c with Caller => Some (c,[]) | SavedWord _ => None | At _ => match fuel with
 | O => None | S n => match advance c with
   | Some (next,es) => match walk advance n next with
     | Some (last,tail) => Some (last,es++tail) | None => None end
   | None => None end end end.
Definition path fuel p l c := walk (dispatch p l) fuel c.

Lemma walk_project {A B} (f : A -> list B) advance projected :
 (forall c, projected c = option_map (fun '(last,es) => (last,flat_map f es)) (advance c)) ->
 forall fuel c, walk projected fuel c =
 option_map (fun '(last,es) => (last,flat_map f es)) (walk advance fuel c).
Proof.
 intro Step; induction fuel as [|n IH]; intro c; cbn [walk];
 destruct (rip c); try reflexivity.
 rewrite Step; destruct (advance c) as [[next es]|]; cbn; [|reflexivity].
 rewrite IH; destruct (walk advance n next) as [[last tail]|]; cbn; [|reflexivity].
 now rewrite flat_map_app.
Qed.
Lemma path_returns fuel p l c last es :
 path fuel p l c = Some (last,es) ->
 forall s, returns p l (c,s) (last,effects p es s).
Proof.
 revert c last es; induction fuel as [|n IH]; intros c last es H s;
 cbn [path walk] in H; destruct (rip c) eqn:PC; try discriminate;
 try (inversion H; subst; split; [constructor | exact PC]).
 destruct (dispatch p l c) as [[next prefix]|] eqn:D; try discriminate.
 fold (path n p l next) in H.
 destruct (path n p l next) as [[fin tail]|] eqn:T; try discriminate.
 inversion H; subst. unfold effects; rewrite fold_left_app.
 destruct (IH _ _ _ T (effects p prefix s)) as [R End].
 split; [eapply more; [unfold step;cbn;rewrite D;reflexivity|exact R]|exact End].
Qed.

Lemma returned_is_final p l s t :
 rip (fst s) = Caller -> reaches p l s t -> s = t.
Proof.
 intros End R. destruct R as [|s u t S R]; auto.
 unfold step,dispatch,at_block in S. rewrite End in S; discriminate.
Qed.

Theorem return_unique p l initial first second :
 returns p l initial first -> returns p l initial second -> first = second.
Proof.
 intros [R End]. revert second. induction R as [s|s t u S R IH];
 intros second [T E]; [eapply returned_is_final; eauto|].
 inversion T as [|s' t' u' S' R']; subst.
 - symmetry; eapply returned_is_final; [exact E|eapply more; eauto].
 - rewrite S in S'; inversion S'; subst. apply IH; [exact End|split;assumption].
Qed.
