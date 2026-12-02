(* Word circuits, symbolic frames and return traces of the core mask walker. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits.
From Machine.core Require State.
From Machine.sym.assembly Require Instructions.
Import ListNotations. Local Open Scope Z_scope.
Local Notation put := Instructions.put.

(* A word circuit denotes each of the eight lanes independently. Mask bits
   are 0 or 1. KMOVW assembles those bits before scalar control observes them. *)
Inductive arg := Lit (n:Z) | Input (base row:nat) | Initial (reg:nat) | Wire (id:nat) | UpperCleared (prior:arg).
Inductive gate :=
| AddQ (a b:arg) | SubQ (a b:arg) | MulQ (a b:arg) | AndQ (a b:arg)
| ShiftQ (a:arg) (n:nat) | MaddQ (high:bool) (acc a b:arg)
| EqQ (a b:arg) | OrK (a b:arg)
| LeftQ (a:arg) (n:nat) | MinUQ (a b:arg) | LessUQ (a b:arg).
Fixpoint operand (lane:nat) (input:nat->nat->Z) (initial wire:nat->Z) a := match a with
 | Lit n=>n | Input b i=>input b i | Initial r=>initial r | Wire i=>wire i | UpperCleared p=>if Nat.ltb lane 2 then operand lane input initial wire p else 0 end.
Definition denote (v:arg->Z) g := match g with
 | AddQ a b=>Bits.vpaddq (v a) (v b) | SubQ a b=>Bits.vpsubq (v a) (v b)
 | MulQ a b=>Bits.vpmullq (v a) (v b) | AndQ a b=>Z.land (v a) (v b)
 | ShiftQ a n=>Bits.vpsrlq (v a) n | MaddQ h acc a b=>Bits.madd52 h (v acc) (v a) (v b)
 | LeftQ a n=>Bits.vpsllq (v a) n
 | MinUQ a b=>Z.min (Bits.w64 (v a)) (Bits.w64 (v b))
 | LessUQ a b=>if Bits.w64 (v a) <? Bits.w64 (v b) then 1 else 0
 | EqQ a b=>if v a =? v b then 1 else 0 | OrK a b=>Z.lor (v a) (v b) end.
Definition circuit := list gate.
Fixpoint evaluate lane gs n input initial (w:nat->Z) := match gs with
 | []=>w | g::tail=>evaluate lane tail (S n) input initial
      (put w n (denote (operand lane input initial w) g)) end.
Definition value lane gs input initial :=
 operand lane input initial (evaluate lane gs O input initial (fun _=>0)).
Definition mask_word := Bits.pack_bits.

(* The two input regions are read-only views of arrays of 64-byte vectors.
   Stack offsets use the 64-byte-aligned origin below the incoming RSP.
   Calls, spills and saved RBP use the same qword slots. A vector reload
   succeeds only if all eight lanes still belong to the stored vector. *)
Inductive slot := CallerPC | SavedBP | CodePC (pc:Z) | LaneWord (a:arg) (lane:nat).
Definition arg_dec (a b:arg) : {a=b}+{a<>b}.
Proof. decide equality; first [apply Z.eq_dec|apply Nat.eq_dec]. Defined.
Record frame := Frame { sp:Z; bp:option Z; stack:Z->option slot }.
Definition write_slot (m:Z->option slot) a x := fun k=>if k=?a then Some x else m k.
Definition initial_frame entry := Frame entry None (write_slot (fun _=>None) entry CallerPC).
Definition push f s := let a:=sp f-8 in Frame a (bp f) (write_slot (stack f) a s).
Definition pop f := Frame (sp f+8) (bp f) (stack f).
Definition write_vec f a v := Frame (sp f) (bp f) (fold_left
 (fun m j=>write_slot m (a+8*Z.of_nat j) (LaneWord v j)) (seq 0 8) (stack f)).
Definition read_vec f a := match stack f a with
 | Some (LaneWord v O)=>if forallb (fun j=>match stack f (a+8*Z.of_nat j) with
   | Some(LaneWord w k)=>Nat.eqb j k && (if arg_dec v w then true else false)
   | _=>false end) (seq 0 8) then Some v else None | _=>None end.
Definition load (rows : nat -> nat) f (base : nat) d := match base with
 | 7%nat | 6%nat=>if (0<=?d)&&(d <? 64 * Z.of_nat (rows base))&&(d mod 64=?0)
    then Some(Input base (Z.to_nat (d/64))) else None
 | 4%nat=>read_vec f (sp f+d) | _=>None end.
Fixpoint little bs := match bs with []=>0 | b::t=>b+256*little t end.

Inductive last_flags := IncomingFlags | MaskTest (a:arg) | EaxCompare (a:arg) (imm:Z)
 | AlignedStack (new:Z) | SubtractedStack (old imm:Z).
Record data := Data { regs:nat->arg; masks:nat->option arg; eax:option arg;
                      flags:last_flags; count:nat; reversed:circuit }.
Definition cmp s:=match flags s with
 | MaskTest a=>Some(a,0) | EaxCompare a imm=>Some(a,imm) | _=>None end.
Definition initial_data := Data Initial (fun _=>None) None IncomingFlags O [].
Definition assign s r a := Data (put (regs s) r a) (masks s) (eax s) (flags s) (count s) (reversed s).
Definition emit s r g := Data (put (regs s) r (Wire (count s))) (masks s) (eax s) (flags s)
                         (S(count s)) (g::reversed s).
Definition emit_mask s k g := Data (regs s) (put (masks s) k (Some(Wire (count s))))
                         (eax s) (flags s) (S(count s)) (g::reversed s).
(* A stored vector refers to the lanes at the instant of the store. Its
   reversed circuit shares the same gate prefix as the executing state. *)
Inductive stored_value := IncomingBP | ReturnAddress (next:Z)
 | VectorLanes (reversed_gates:circuit) (source:arg).
Record access := Access { instruction_pc:Z; base_register:nat; stack_offset:Z; stored:stored_value }.
Definition byte_count a:Z:=match stored a with VectorLanes _ _=>64 | _=>8 end.
Record exit_registers := ExitRegisters { final_vectors:nat->arg; final_masks:nat->option arg; final_flags:last_flags }.
(* A routine's trace as Machine.sym.Walk computes it: a branch on a mask
   word splits it, each stack store is recorded, and an exit names the
   circuit and the argument returned in EAX. *)
Inductive trace (A:Type) :=
| Fault
| Exit (gs:circuit) (result:arg) (registers:A)
| Branch (gs:circuit) (mask:arg) (imm:Z) (taken fallthrough:trace A)
| Written (at_site:access) (rest:trace A).
Arguments Fault {A}.
Arguments Exit {A}.
Arguments Branch {A}.
Arguments Written {A}.

Fixpoint erase_writes {A} (t:trace A) : trace unit := match t with
 | Written _ rest=>erase_writes rest
 | Branch gs a imm yes no=>Branch gs a imm (erase_writes yes) (erase_writes no)
 | Exit gs a _=>Exit gs a tt | Fault=>Fault end.
Definition mask_value gs a (input : nat -> nat -> nat -> Z) (initial : nat -> nat -> Z) :=
  mask_word 8 (fun j => value j gs (input j) (initial j) a).

Fixpoint result {A} (t:trace A) input initial := match t with
  | Fault => None
  | Written _ rest=>result rest input initial
  | Exit gs a _ => Some (mask_value gs a input initial)
  | Branch gs a imm yes no =>
    result (if mask_value gs a input initial =? imm then yes else no) input initial
  end.

Lemma erase_result {A} (t:trace A) input initial : result (erase_writes t) input initial=result t input initial.
Proof.
 induction t;cbn [erase_writes result];try reflexivity;try assumption.
 destruct (_=?_);assumption.
Qed.

Fixpoint writes_on {A} (t:trace A) input initial := match t with
 | Written a rest=>a::writes_on rest input initial
 | Branch gs a imm yes no=>writes_on (if mask_value gs a input initial=?imm then yes else no) input initial
 | _=>[] end.
Definition in_frame bottom top a := base_register a=4%nat /\
 bottom<=stack_offset a /\ stack_offset a+byte_count a<=top.
Fixpoint check_writes {A} bottom top (t:trace A) := match t with
 | Fault=>false | Exit _ _ _=>true
 | Branch _ _ _ yes no=>check_writes bottom top yes && check_writes bottom top no
 | Written a rest=> Nat.eqb (base_register a) 4 && (bottom<=?stack_offset a) &&
   (stack_offset a+byte_count a<=?top) && check_writes bottom top rest end.

Lemma all_branch_writes {A} bottom top (t:trace A) : check_writes bottom top t=true ->
 forall input initial, Forall (in_frame bottom top) (writes_on t input initial) /\
 exists mask,result t input initial=Some mask.
Proof.
 induction t;intros H input initial;cbn [check_writes] in H;cbn [writes_on result].
 - discriminate.
 - split;[constructor|eauto].
 - apply andb_true_iff in H as [Y N];destruct (_=?_);[apply IHt1|apply IHt2];assumption.
 - repeat rewrite andb_true_iff in H;destruct H as [[[B L] U] R].
   destruct (IHt R input initial) as [W E];split;[constructor|exact E];[|exact W].
   unfold in_frame;apply Nat.eqb_eq in B;apply Z.leb_le in L,U;auto.
Qed.

Definition stack_writes {A} depth pad (t:trace A) := forall input initial,
 let top:=8+16*Z.of_nat pad in Forall (in_frame (top-depth) top) (writes_on t input initial) /\
 exists mask,result t input initial=Some mask.
