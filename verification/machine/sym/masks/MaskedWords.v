From Machine.core Require Bits.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.packing.Packed sym.cursors.LinkedCalls sym.regions.ByteMemory sym.cursors.WordSemantics.
From Machine.core Require State Instr Encode Step.
Import ListNotations. Local Open Scope Z_scope.

(* One lane of a register-only EVEX.512 qword block, with RIP-relative
   broadcast loads. Predicates above lane seven are cleared by comparisons.
   KMOVW later reads sixteen predicate bits, including those high bits. *)
Inductive operand := Reg (r:nat) | Rip (address:Z).
Inductive comparison := EqualQ | BelowU | AtLeastU.
(* The comparison is the core's, at the predicate number that VPCMPUQ
   encodes; equality is predicate zero and has its own instruction. *)
Definition predicate pred : Z := match pred with EqualQ=>0 | BelowU=>1 | AtLeastU=>5 end.
Definition holds pred a b := Step.cmp_holds (predicate pred) a b.

(* A program is written as items: core instructions that still wait for the
   address of their end, from which a RIP-relative operand takes its
   displacement. [link] places them one after another. The displacement is
   written [-next+t] so that an item resolved at address zero carries its
   target by computation. *)
Definition item := Z -> Instr.instr.
Definition cmp_instr pred dst gate a (src:Instr.vsrc) := match pred with
 | EqualQ=>Instr.VPCMPEQQ dst gate a src
 | BelowU=>Instr.VPCMPUQ dst gate a src 1 | AtLeastU=>Instr.VPCMPUQ dst gate a src 5 end.
Definition Compare pred dst gate a b : item := fun next=>cmp_instr pred dst gate a
 (match b with Reg r=>Instr.VReg r | Rip t=>Instr.VBcst (Instr.RipRel (-next+t)) end).
Definition Union d a b : item := fun _=>Instr.KBIN Instr.KOR d a b.
Definition Xor d a b : item := fun _=>Instr.VBIN Instr.VPXORQ d 0 false a (Instr.VReg b).
Definition MoveImm (wide:bool) x : item :=
 fun _=>if wide then Instr.MOVri64 State.RAX x else Instr.MOVri32 State.RAX x.
Definition Splat d : item := fun _=>Instr.VPBROADCASTQr d State.RAX.
Definition Add d k a b : item := fun _=>Instr.VBIN Instr.VPADDQ d k false a (Instr.VReg b).
Definition Blend d k a b : item := fun _=>Instr.VPBLENDMQ d k a b.
Definition size i := Z.of_nat (length (Encode.encode i)).
(* The length of an item does not depend on the address. *)
Fixpoint link pc (items:list item) : list Instr.instr := match items with
 | []=>[]
 | f::rest=>let next:=pc+size (f 0) in f next::link next rest end.

(* Exactly the instructions the items build, with encodable operands. *)
Definition valid i :=
 let rhs b:=match b with Instr.VReg _ | Instr.VBcst (Instr.RipRel _)=>true | _=>false end in
 match i with
 | Instr.VPCMPEQQ _ _ _ b=>rhs b
 | Instr.VPCMPUQ _ _ _ b p=>rhs b && ((p=?1) || (p=?5))
 | Instr.KBIN Instr.KOR _ _ _ | Instr.VPBLENDMQ _ _ _ _
 | Instr.VBIN Instr.VPXORQ _ O false _ (Instr.VReg _)
 | Instr.VBIN Instr.VPADDQ _ _ false _ (Instr.VReg _)
 | Instr.MOVri32 State.RAX _ | Instr.MOVri64 State.RAX _
 | Instr.VPBROADCASTQr _ State.RAX=>true
 | _=>false end && Instr.valid i.
Definition assemble ops := if forallb valid ops then Some (flat_map Encode.encode ops) else None.

Record lane := Lane { zmm:nat->Z; mask:nat->bool; rax:Z }.
(* [next] is the address after the instruction. A RIP-relative source is
   the qword at [next] plus the displacement. *)
Definition step_for_bit (low word_bit:bool) (read:Z->Z) next s i :=
 let v:=zmm s in let k:=mask s in let enabled n:=Step.selected n (k n) in
 let setv r x:=Lane (Packed.update v r x) k (rax s) in
 let setk r x:=Lane v (Packed.update k r x) (rax s) in
 let src b:=match b with Instr.VReg r=>v r | Instr.VBcst (Instr.RipRel d)=>read (next+d) | _=>0 end in
 match i with
 | Instr.VPCMPEQQ d g a b=>setk d (low && enabled g && Step.cmp_holds 0 (v a) (src b))%bool
 | Instr.VPCMPUQ d g a b p=>setk d (low && enabled g && Step.cmp_holds p (v a) (src b))%bool
 | Instr.KBIN Instr.KOR d a b=>setk d (word_bit && (k a || k b))%bool
 | Instr.VBIN Instr.VPXORQ d _ _ a (Instr.VReg b)=>setv d (Z.lxor (v a) (v b))
 | Instr.MOVri32 _ x | Instr.MOVri64 _ x=>Lane v k x
 | Instr.VPBROADCASTQr d _=>setv d (rax s)
 | Instr.VBIN Instr.VPADDQ d g _ a (Instr.VReg b)=>setv d (if enabled g then Bits.vpaddq (v a) (v b) else v d)
 | Instr.VPBLENDMQ d g a b=>setv d (if enabled g then v b else v a)
 | _=>s
 end.
(* A listing at [pc]: each instruction is given the address of its end. *)
Fixpoint run_for_bit low word_bit read pc ops s := match ops with
 | []=>s
 | i::rest=>let next:=pc+size i in
   run_for_bit low word_bit read next rest (step_for_bit low word_bit read next s i) end.
(* Qword vector operations select eight lanes. KORW computes a 16-bit
   result and clears the rest of its 64-bit opmask destination. *)
Definition step (j:nat) := step_for_bit (j<?8)%nat (j<?16)%nat.
Definition run (j:nat) := run_for_bit (j<?8)%nat (j<?16)%nat.

Definition execute pc ops slide (s:cpu) (incoming:nat->nat->bool) j :=
 run j (fun t=>read_word (mem s) (word (slide+t))) pc ops
     (Lane (vectors s j) (incoming j) (regs s 0%nat)).

(* The addresses of the qwords a listing at [pc] reads. *)
Definition target next i := match i with
 | Instr.VPCMPEQQ _ _ _ (Instr.VBcst (Instr.RipRel d))
 | Instr.VPCMPUQ _ _ _ (Instr.VBcst (Instr.RipRel d)) _=>[next+d] | _=>[] end.
Fixpoint targets pc ops := match ops with
 | []=>[] | i::rest=>let next:=pc+size i in target next i++targets next rest end.

(* An item built by the constructors does the same wherever it is linked:
   what its instruction does when it ends at address zero. Proofs about a
   program can therefore fold over its items without tracking addresses. *)
Definition item_step_for_bit low word_bit read s (f:item) := step_for_bit low word_bit read 0 s (f 0).
Definition item_target (f:item) := target 0 (f 0).
Inductive source : item -> Prop :=
 | source_compare pred d g a b : source (Compare pred d g a b)
 | source_union d a b : source (Union d a b)
 | source_xor d a b : source (Xor d a b)
 | source_imm wide x : source (MoveImm wide x)
 | source_splat d : source (Splat d)
 | source_add d k a b : source (Add d k a b)
 | source_blend d k a b : source (Blend d k a b).

Lemma resolved next t : next+(-next+t)=t.
Proof. lia. Qed.

Lemma valid_core i : valid i=true -> Instr.valid i=true.
Proof. intro V;apply andb_true_iff in V;apply V. Qed.

(* Every valid instruction is an item resolved at its own end. *)
Lemma valid_source i next : valid i=true -> exists f, source f /\ f next=i.
Proof.
 destruct i;try discriminate.
 - destruct dst;try discriminate;intros _;exists (MoveImm false imm);split;[constructor|reflexivity].
 - destruct dst;try discriminate;intros _;exists (MoveImm true imm);split;[constructor|reflexivity].
 - destruct op;try discriminate.
   + destruct zero,b;try discriminate;intros _;exists (Add dst k a z);split;constructor.
   + destruct k,zero,b;try discriminate;intros _;exists (Xor dst a z);split;constructor.
 - intros _;exists (Blend dst k a b);split;constructor.
 - destruct src;try discriminate;intros _;exists (Splat dst);split;constructor.
 - destruct b as [z| |[|d]];try discriminate;intros _;
   [exists (Compare EqualQ kd kg a (Reg z))|exists (Compare EqualQ kd kg a (Rip (next+d)))];
   split;try constructor;unfold Compare,cmp_instr;repeat f_equal;lia.
 - intro V;assert (P:pred=1 \/ pred=5).
   { destruct b as [z| |[|d]];try discriminate;apply andb_true_iff in V as [V _];
     apply andb_true_iff in V as [_ V];apply orb_true_iff in V;rewrite !Z.eqb_eq in V;exact V. }
   destruct b as [z| |[|d]];try discriminate;destruct P as [-> | ->];
   [exists (Compare BelowU kd kg a (Reg z))|exists (Compare AtLeastU kd kg a (Reg z))|
    exists (Compare BelowU kd kg a (Rip (next+d)))|exists (Compare AtLeastU kd kg a (Rip (next+d)))];
   split;try constructor;unfold Compare,cmp_instr;repeat f_equal;lia.
 - destruct op;try discriminate;intros _;exists (Union d a b);split;constructor.
Qed.

Lemma source_size f next : source f -> size (f next)=size (f 0).
Proof. destruct 1 as [[] ? ? ? []| | | | | |];reflexivity. Qed.

Lemma source_step f low word_bit read next s : source f ->
 step_for_bit low word_bit read next s (f next)=item_step_for_bit low word_bit read s f.
Proof.
 destruct 1 as [[] ? ? ? [|t]| | |[]| | |];try reflexivity;
 unfold item_step_for_bit,Compare;cbn [cmp_instr step_for_bit];now rewrite resolved.
Qed.

Lemma source_target f next : source f -> target next (f next)=item_target f.
Proof.
 destruct 1 as [[] ? ? ? [|t]| | |[]| | |];try reflexivity;
 unfold item_target,Compare;cbn [cmp_instr target];now rewrite resolved.
Qed.

Lemma length_link items : forall pc,length (link pc items)=length items.
Proof. induction items as [|f rest IH];intro pc;[reflexivity|cbn [link length];now rewrite IH]. Qed.

Lemma run_link low word_bit read items : Forall source items -> forall pc s,
 run_for_bit low word_bit read pc (link pc items) s=
 fold_left (item_step_for_bit low word_bit read) items s.
Proof.
 induction 1 as [|f rest F _ IH];intros pc s;[reflexivity|].
 cbn [link run_for_bit fold_left];rewrite (source_size f (pc+size (f 0)) F),(source_step f _ _ _ _ _ F);apply IH.
Qed.

Lemma targets_link items : Forall source items -> forall pc,
 targets pc (link pc items)=flat_map item_target items.
Proof.
 induction 1 as [|f rest F _ IH];intro pc;[reflexivity|].
 cbn [link targets flat_map];rewrite (source_size f (pc+size (f 0)) F),(source_target f _ F);f_equal;apply IH.
Qed.

Lemma assemble_cons i ops code : assemble (i::ops)=Some code ->
 valid i=true /\ exists tail,assemble ops=Some tail /\ code=Encode.encode i++tail.
Proof.
 unfold assemble;cbn [forallb flat_map];destruct (valid i);[|discriminate].
 destruct (forallb valid ops);[|discriminate];intros [= <-];split;[reflexivity|eexists;split;reflexivity].
Qed.
