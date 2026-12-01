From Coq Require Import List ZArith Bool.
From Machine Require Import sym.assembly.IndexedLoad sym.cursors.LinkedCalls sym.cursors.WordSemantics
  sym.regions.ByteMemory sym.packing.Packed.
From Machine.core Require Instr.
Import ListNotations. Local Open Scope Z_scope.

(* A straight-line register/load block has no stores. Every dereference
   therefore observes the block's incoming flat byte memory. The access log
   records the full hardware operand width, even for unused vector lanes. *)
Inductive term :=
| K (n:Z) | G (r:nat) | V (r j:nat)
| Plus (a b:term) | Times (a b:term) | W64 (a:term) | W32 (a:term)
| Band (a b:term) | Bxor (a b:term) | Bor (a b:term) | Right (a:term) (n:nat)
| Read (width:nat) (addr:term).
Scheme Equality for term.
Fixpoint eval (s:cpu) e := match e with
| K n => n | G r => regs s r | V r j => vectors s j r
| Plus a b => eval s a + eval s b | Times a b => eval s a * eval s b
| W64 a => word (eval s a) | W32 a => eval s a mod 2^32
| Band a b => Z.land (eval s a) (eval s b) | Bxor a b => Z.lxor (eval s a) (eval s b)
| Bor a b => Z.lor (eval s a) (eval s b) | Right a n => Z.shiftr (eval s a) (Z.of_nat n)
| Read n a => read_le n (mem s) (eval s a) end.

Inductive zflag := Incoming | Undefined | IsZero (e:term).
Record symbolic := State {
  gp : nat -> term; vec : nat -> nat -> term; zf : zflag;
  loads : list (term * nat)
}.
Definition initial := State G V Incoming [].
Definition effective g a := W64 (Plus (if indexed a then Plus (g (base a)) (g 0%nat)
                                      else g (base a)) (K (displacement a))).
Definition setg s d t flag := State (Packed.update (gp s) d t) (vec s) flag (loads s).
Definition set32 s d t := let w := W32 t in setg s d w (IsZero w).
Definition setv s d row := State (gp s) (Packed.update (vec s) d row) (zf s) (loads s).
(* Construct the symbolic result and the access log from the same effective
   address. A half-vector read contributes one 32-byte operand even if a
   later permutation discards some qwords. *)
Definition read_operand s a width (build : term -> symbolic) :=
  let addr := effective (gp s) a in
  let result := build addr in
  State (gp result) (vec result) (zf result) ((addr,width) :: loads s).
Definition at_lane addr j := Read 8 (Plus addr (K (8*Z.of_nat j))).
(* The forms [IndexedLoad.valid] accepts, with the registers each names.
   Every other instruction leaves the state as it is. *)
Definition step s (op : Instr.instr) :=
  let g := gp s in let v := vec s in let f := zf s in let n := gpr_index in
  let unpack h d a b := setv s d (fun j=>let '(r,l):=Packed.unpack_source h a b j in v r l) in
  match op with
  | Instr.LEA d (Instr.Mem b (Some (i, Instr.S2)) Instr.NoDisp) =>
      setg s (n d) (W64 (Plus (g (n b)) (Times (K 2) (g (n i))))) f
  | Instr.MOVrm Instr.W64 d a => read_operand s (of_core 1 a) 8%nat (fun addr=>setg s (n d) (Read 8 addr) f)
  | Instr.VBIN Instr.VPUNPCKLQDQ d _ _ a (Instr.VReg b) => unpack false d a b
  | Instr.VBIN Instr.VPUNPCKHQDQ d _ _ a (Instr.VReg b) => unpack true d a b
  | Instr.VSHUFI64X2 d a b i =>
      setv s d (fun j=>let '(r,l):=Packed.shuffle_source a b (Z.to_nat i) j in v r l)
  | Instr.MOVZXrm two d a =>
      let w := if two then 2%nat else 1%nat in
      read_operand s (of_core 1 a) w (fun addr => setg s (n d) (Read w addr) f)
  | Instr.MOVrr Instr.W32 d r => setg s (n d) (W32 (g (n r))) f
  | Instr.SHIFT false Instr.W32 r count => set32 s (n r) (Right (W32 (g (n r))) (Z.to_nat count))
  | Instr.ALUri Instr.And Instr.W32 d imm _ => set32 s (n d) (Band (g (n d)) (K imm))
  | Instr.ALUri Instr.Xor Instr.W32 d imm _ => set32 s (n d) (Bxor (g (n d)) (K imm))
  | Instr.ALUrr Instr.Or Instr.W32 d r => set32 s (n d) (Bor (g (n d)) (g (n r)))
  | Instr.IMUL3 Instr.W32 d r imm _ => setg s (n d) (W32 (Times (g (n r)) (K imm))) Undefined
  | Instr.ALUrm Instr.Add Instr.W64 d a => read_operand s (of_core 1 a) 8%nat (fun addr =>
      let t := W64 (Plus (g (n d)) (Read 8 addr)) in setg s (n d) t (IsZero t))
  | Instr.VMOVDQUy d a => read_operand s (of_core 1 a) 32%nat (fun addr =>
      setv s d (fun j => if (j <? 4)%nat then at_lane addr j else K 0))
  | Instr.VMOV false d _ _ (Instr.VMem a) =>
      read_operand s (of_core 64 a) 64%nat (fun addr => setv s d (at_lane addr))
  | Instr.VINSERTI64X4 d r a imm => read_operand s (of_core 32 a) 32%nat (fun addr => setv s d (fun j =>
      if Bool.eqb (4 <=? j)%nat (imm =? 1) then at_lane addr (j mod 4)%nat else v r j))
  | _ => s
  end.
(* Split a goal about [step s op] into the branches of [step]. *)
Ltac step_cases op := destruct op;cbn [step];repeat match goal with |-context[match ?x with _=>_ end]=>
  is_var x;destruct x;cbn [step] end.
Definition summary code := fold_left step code initial.
Definition execute code s :=
  let t:=summary code in
  CPU (fun r=>eval s (gp t r)) (fun j r=>eval s (vec t r j))
      (match zf t with Incoming=>flag s | Undefined=>None | IsZero e=>Some (eval s e =? 0) end)
      (mem s).

(* The step of each form of [IndexedLoad], in its own arguments. The forms
   without an equation here step by computation. *)
Local Ltac form := cbn [step];rewrite ?of_core_addr,?index_gpr_nat,?Nat2Z.id by (assumption || reflexivity).
Lemma step_LeaTwice s d i : (d < 16)%nat -> (i < 16)%nat ->
  step s (LeaTwice d i) = setg s d (W64 (Plus (gp s d) (Times (K 2) (gp s i)))) (zf s).
Proof. intros D I. unfold LeaTwice. now form. Qed.
Lemma step_LoadG s d a : (d < 16)%nat -> (base a < 16)%nat ->
  step s (LoadG d a) = read_operand s a 8 (fun addr => setg s d (Read 8 addr) (zf s)).
Proof. intros D B. unfold LoadG. now form. Qed.
Lemma step_UnpackWords s h d a b : step s (UnpackWords h d a b) =
  setv s d (fun j => let '(r,l) := Packed.unpack_source h a b j in vec s r l).
Proof. now destruct h. Qed.
Lemma step_ShuffleWords s d a b i : step s (ShuffleWords d a b i) =
  setv s d (fun j => let '(r,l) := Packed.shuffle_source a b i j in vec s r l).
Proof. unfold ShuffleWords. now form. Qed.
Lemma step_MovZX s two a : (base a < 16)%nat -> step s (MovZX two a) =
  let n := if two then 2%nat else 1%nat in read_operand s a n (fun addr => setg s 0%nat (Read n addr) (zf s)).
Proof. intro B. unfold MovZX. now form. Qed.
Lemma step_ShrR11d s n : step s (ShrR11d n) = set32 s 11%nat (Right (W32 (gp s 11%nat)) n).
Proof. unfold ShrR11d. now form. Qed.
Lemma step_And32 s d n : (d < 16)%nat -> step s (And32 d n) = set32 s d (Band (gp s d) (K n)).
Proof. intro D. unfold And32. now form. Qed.
Lemma step_AddRax s a : (base a < 16)%nat -> step s (AddRax a) = read_operand s a 8 (fun addr =>
  let t := W64 (Plus (gp s 0%nat) (Read 8 addr)) in setg s 0%nat t (IsZero t)).
Proof. intro B. unfold AddRax. now form. Qed.
Lemma step_LoadY s d a : (base a < 16)%nat -> step s (LoadY d a) = read_operand s a 32 (fun addr =>
  setv s d (fun j => if (j <? 4)%nat then at_lane addr j else K 0)).
Proof. intro B. unfold LoadY. now form. Qed.
Lemma step_LoadZ s d a : (base a < 16)%nat ->
  step s (LoadZ d a) = read_operand s a 64 (fun addr => setv s d (at_lane addr)).
Proof. intro B. unfold LoadZ. now form. Qed.
Lemma step_InsertY s d r a upper : (base a < 16)%nat -> step s (InsertY d r a upper) =
  read_operand s a 32 (fun addr => setv s d (fun j =>
    if Bool.eqb (4 <=? j)%nat upper then at_lane addr (j mod 4)%nat else vec s r j)).
Proof. intro B. unfold InsertY. form. now destruct upper. Qed.
