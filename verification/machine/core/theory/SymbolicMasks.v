(* Register-only blocks of EVEX.512 qword operations under opmasks,
   evaluated one lane at a time.

   A lane holds the qword of every vector register at one lane index, the
   bit of every opmask at that index, and RAX. [step_for_bit] follows qword
   comparisons into an opmask (gated by another opmask, with a register or a
   RIP-relative broadcast operand), KORW, VPXORQ, immediate moves into RAX,
   broadcasts of RAX, VPADDQ under an opmask and VPBLENDMQ. Comparisons clear
   the opmask bits above lane seven and KORW the bits above fifteen.

   A program is written as items: instructions that still wait for the
   address of their end, from which a RIP-relative operand takes its
   displacement. [execute] runs a linked block from a core state under any
   permissions that fetch its bytes and read the qwords it addresses: every
   lane, every opmask bit and RAX of the state reached are the lane
   evaluator's, and memory, the flags and the other registers are kept. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads RoundTrip Program Memory.
From Machine.core.theory Require Permissions BitWords.
Import ListNotations. Local Open Scope Z_scope.
Module G := Machine.core.Access.

Inductive operand := Reg (r:nat) | Rip (address:Z).
Inductive comparison := EqualQ | BelowU | AtLeastU.
(* The comparison is the core's, at the predicate number that VPCMPUQ
   encodes; equality is predicate zero and has its own instruction. *)
Definition predicate pred : Z := match pred with EqualQ=>0 | BelowU=>1 | AtLeastU=>5 end.
Definition holds pred a b := cmp_holds (predicate pred) a b.

(* The displacement is written [-next+t] so that an item resolved at
   address zero carries its target by computation. *)
Definition item := Z -> instr.
Definition cmp_instr pred dst gate a (src:vsrc) := match pred with
 | EqualQ=>VPCMPEQQ dst gate a src
 | BelowU=>VPCMPUQ dst gate a src 1 | AtLeastU=>VPCMPUQ dst gate a src 5 end.
Definition Compare pred dst gate a b : item := fun next=>cmp_instr pred dst gate a
 (match b with Reg r=>VReg r | Rip t=>VBcst (RipRel (-next+t)) end).
Definition Union d a b : item := fun _=>KBIN KOR d a b.
Definition Xor d a b : item := fun _=>VBIN VPXORQ d 0 false a (VReg b).
Definition MoveImm (wide:bool) x : item :=
 fun _=>if wide then MOVri64 RAX x else MOVri32 RAX x.
Definition Splat d : item := fun _=>VPBROADCASTQr d RAX.
Definition Add d k a b : item := fun _=>VBIN VPADDQ d k false a (VReg b).
Definition Blend d k a b : item := fun _=>VPBLENDMQ d k a b.
Definition size i := Z.of_nat (length (encode i)).
(* The length of an item does not depend on the address. *)
Fixpoint link pc (items:list item) : list instr := match items with
 | []=>[]
 | f::rest=>let next:=pc+size (f 0) in f next::link next rest end.

(* Exactly the instructions the items build, with encodable operands. *)
Definition valid i :=
 let rhs b:=match b with VReg _ | VBcst (RipRel _)=>true | _=>false end in
 match i with
 | VPCMPEQQ _ _ _ b=>rhs b
 | VPCMPUQ _ _ _ b p=>rhs b && ((p=?1) || (p=?5))
 | KBIN KOR _ _ _ | VPBLENDMQ _ _ _ _
 | VBIN VPXORQ _ O false _ (VReg _)
 | VBIN VPADDQ _ _ false _ (VReg _)
 | MOVri32 RAX _ | MOVri64 RAX _
 | VPBROADCASTQr _ RAX=>true
 | _=>false end && Instr.valid i.
Definition assemble ops := if forallb valid ops then Some (flat_map encode ops) else None.

Record lane_state := Lane { zmm:nat->Z; mask:nat->bool; rax:Z }.
Definition update {A} (f:nat->A) i a j := if Nat.eqb j i then a else f j.
(* [next] is the address after the instruction. A RIP-relative source is
   the qword at [next] plus the displacement. *)
Definition step_for_bit (low word_bit:bool) (read:Z->Z) next s i :=
 let v:=zmm s in let k:=mask s in let enabled n:=selected n (k n) in
 let setv r x:=Lane (update v r x) k (rax s) in
 let setk r x:=Lane v (update k r x) (rax s) in
 let src b:=match b with VReg r=>v r | VBcst (RipRel d)=>read (next+d) | _=>0 end in
 match i with
 | VPCMPEQQ d g a b=>setk d (low && enabled g && cmp_holds 0 (v a) (src b))%bool
 | VPCMPUQ d g a b p=>setk d (low && enabled g && cmp_holds p (v a) (src b))%bool
 | KBIN KOR d a b=>setk d (word_bit && (k a || k b))%bool
 | VBIN VPXORQ d _ _ a (VReg b)=>setv d (Z.lxor (v a) (v b))
 | MOVri32 _ x | MOVri64 _ x=>Lane v k x
 | VPBROADCASTQr d _=>setv d (rax s)
 | VBIN VPADDQ d g _ a (VReg b)=>setv d (if enabled g then vpaddq (v a) (v b) else v d)
 | VPBLENDMQ d g a b=>setv d (if enabled g then v b else v a)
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

(* The addresses of the qwords a listing at [pc] reads. *)
Definition target next i := match i with
 | VPCMPEQQ _ _ _ (VBcst (RipRel d))
 | VPCMPUQ _ _ _ (VBcst (RipRel d)) _=>[next+d] | _=>[] end.
Fixpoint targets pc ops := match ops with
 | []=>[] | i::rest=>let next:=pc+size i in target next i++targets next rest end.

(* An item built by the constructors does the same wherever it is linked:
   what its instruction does when it ends at address zero. *)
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
 valid i=true /\ exists tail,assemble ops=Some tail /\ code=encode i++tail.
Proof.
 unfold assemble;cbn [forallb flat_map];destruct (valid i);[|discriminate].
 destruct (forallb valid ops);[|discriminate];intros [= <-];split;[reflexivity|eexists;split;reflexivity].
Qed.

(* The lanes a core state holds. *)
Definition advance slide read next i (vs:nat->lane_state) j :=
  step j (fun t=>read (w64 (slide+t))) next (vs j) i.

Record agrees (c:state) (vs:nat->lane_state) : Prop := {
  vector_value : forall r j, (j<8)%nat -> lane c r j = zmm (vs j) r;
  mask_value : forall k j, (j<64)%nat -> kbit c k j = mask (vs j) k;
  acc_value : forall j, reg c RAX = rax (vs j)
}.
Definition lanes_of (c:state) j := Lane (fun r=>lane c r j) (fun k=>kbit c k j) (reg c RAX).
Lemma agrees_lanes c : agrees c (lanes_of c).
Proof. constructor;reflexivity. Qed.

Lemma masked_none c z d f j : masked c 0 z d f j = f j.
Proof. reflexivity. Qed.
Lemma lane_canonical c r j : w64 (lane c r j) = lane c r j.
Proof. apply w64_idem. Qed.

Lemma vector_update c vs d f ys :
  agrees c vs ->
  (forall j, (j<8)%nat -> w64 (f j) = zmm (ys j) d) ->
  (forall j r, r<>d -> zmm (ys j) r=zmm (vs j) r) ->
  (forall j k, mask (ys j) k=mask (vs j) k) ->
  (forall j, rax (ys j)=rax (vs j)) -> agrees (set_vec c d f) ys.
Proof.
  intros [V K A] D Other Masks Acc. constructor.
  - intros r j J. rewrite lane_set_vec. destruct (Nat.eqb_spec r d) as [->|N].
    + apply D,J.
    + rewrite Other by exact N. apply V,J.
  - intros. rewrite kbit_set_vec,Masks. apply K;assumption.
  - intro j. rewrite reg_set_vec,Acc. apply A.
Qed.

Lemma mask_update c vs d f ys :
  agrees c vs ->
  (forall j, (j<64)%nat -> f j=mask (ys j) d) ->
  (forall j k, k<>d -> mask (ys j) k=mask (vs j) k) ->
  (forall j r, zmm (ys j) r=zmm (vs j) r) ->
  (forall j, rax (ys j)=rax (vs j)) -> agrees (set_mask c d f) ys.
Proof.
  intros [V K A] D Other Vectors Acc. constructor.
  - intros. rewrite lane_set_mask,Vectors. apply V;assumption.
  - intros k j J. rewrite kbit_set_mask. destruct (Nat.eqb_spec k d) as [->|N].
    + rewrite (proj2 (Nat.ltb_lt j 64) ltac:(lia)). exact (D j J).
    + rewrite Other by exact N. apply K,J.
  - intro j. rewrite reg_set_mask,Acc. apply A.
Qed.

Definition registers_only c t :=
  (forall a,byte t a=byte c a) /\ zf t=zf c /\ cf t=cf c /\
  forall g,g<>RAX -> reg t g=reg c g.

Lemma pc_agrees c vs x : agrees c vs -> agrees (with_pc c x) vs.
Proof. destruct 1;constructor;assumption. Qed.

Local Ltac compute_lane :=
  unfold advance; cbn [step step_for_bit mask zmm rax Compare cmp_instr Union Xor MoveImm Splat Add Blend].
Local Ltac other_register :=
  intros ? r N; compute_lane; unfold update; rewrite (proj2 (Nat.eqb_neq _ _) N);reflexivity.
Local Ltac destination :=
  unfold update;rewrite Nat.eqb_refl.
Local Ltac begin_op :=
  eexists;split;[reflexivity|split;[reflexivity|split;
    [unfold registers_only;repeat split;try reflexivity;intros;apply reg_set_reg_other;congruence|]]];
  apply pc_agrees.

(* One instruction that ends at [next]. *)
Lemma operation slide next i pol c vs read :
  valid i = true -> (forall a,load 8 c a=read a) -> agrees c vs ->
  exists t, exec pol i (slide+next) c=Some t /\ rip t=w64 (slide+next) /\
    registers_only c t /\ agrees t (advance slide read next i vs).
Proof.
  intros Valid Read A. destruct A as [V K Acc].
  assert (A:agrees c vs) by (constructor;assumption).
  destruct (valid_source i next Valid) as (f & Src & <-).
  destruct Src as [p d g a rhs|d a b|d a b|wide x|d|d g a b|d g a b].
  - destruct rhs as [b|target].
    + destruct p; (begin_op; eapply mask_update;[exact A| |other_register|reflexivity|reflexivity]);
        intros j J;compute_lane;destination;
        (destruct (Nat.ltb_spec j 8) as [L|L];[|reflexivity]);
        unfold enabled, selected; cbn [vsrc_value]; rewrite (K _ _ J), !(V _ _ L);reflexivity.
    + assert (EA : slide+next+(-next+target)=slide+target) by ring.
      destruct p; (begin_op; eapply mask_update;[exact A| |other_register|reflexivity|reflexivity]);
        intros j J;compute_lane;destination;
        (destruct (Nat.ltb_spec j 8) as [L|L];[|reflexivity]);
        unfold enabled, selected; rewrite (K _ _ J),(V _ _ L);
        cbn [vsrc_value ea];rewrite EA,resolved,<-Read;reflexivity.
  - begin_op. eapply mask_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    now rewrite !(K _ _ J).
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    rewrite masked_none. cbn [vbin_lane vsrc_value].
    rewrite w64_small by (apply BitWords.xor_word;apply w64_range). now rewrite !(V _ _ J).
  - apply valid_core in Valid.
    destruct wide; begin_op;constructor;try assumption;intro j;rewrite reg_set_reg_same;
      compute_lane;cbn [MoveImm Instr.valid] in Valid;
      apply andb_true_iff in Valid as [Lo Hi];apply Z.leb_le in Lo;apply Z.ltb_lt in Hi;
      unfold trunc,w64;rewrite (Z.mod_small x) by lia;apply Z.mod_small;lia.
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    rewrite w64_small by apply reg_range. apply Acc.
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    unfold masked,enabled, selected. rewrite (K g j ltac:(lia)).
    destruct ((g=?0)%nat || mask (vs j) g)%bool.
    + cbn [vbin_lane vsrc_value]. unfold vpaddq. rewrite w64_idem,!(V _ _ J).
      reflexivity.
    + cbn. rewrite lane_canonical. apply V,J.
  - begin_op. eapply vector_update;[exact A| |other_register|reflexivity|reflexivity].
    intros j J;compute_lane;destination.
    unfold enabled, selected. rewrite (K g j ltac:(lia)).
    destruct ((g=?0)%nat || mask (vs j) g)%bool;rewrite lane_canonical;apply V,J.
Qed.

Definition lanes_after slide read pc ops vs j :=
  run j (fun t => read (w64 (slide+t))) pc ops (vs j).

Lemma block slide pol ops : forall pc bytes c vs read,
  assemble ops = Some bytes -> loaded c (slide+pc) bytes ->
  0<=slide+pc -> slide+pc+Z.of_nat (length bytes)<=2^64 -> rip c=w64 (slide+pc) ->
  (forall a,load 8 c a=read a) -> agrees c vs ->
  exists t, Step.run pol (length ops) c=Some t /\ registers_only c t /\
    rip t=w64 (slide+pc+Z.of_nat(length bytes)) /\ agrees t (lanes_after slide read pc ops vs).
Proof.
 induction ops as [|i ops IH];intros pc bytes c vs read Asm Map Lo Hi IP Read A.
 - injection Asm as <-;exists c;split;[reflexivity|split;[unfold registers_only;repeat split;reflexivity|]].
   split;[cbn [length Z.of_nat];now rewrite Z.add_0_r|exact A].
 - destruct (assemble_cons _ _ _ Asm) as (Valid & tail & Rest & ->).
   pose proof (valid_core _ Valid) as Core;pose proof (proj1 (encode_length _ Core)) as Len.
   rewrite length_app,Nat2Z.inj_add in Hi.
   destruct (operation slide (pc+size i) i pol c vs read Valid Read A) as (u & Exec & At & [Mem [ZF [CF Gs]]] & U).
   assert (One:Step.step pol c=Some u).
   { rewrite (step_encoded pol c _ i tail Core Map ltac:(rewrite IP;apply w64_small;lia)).
     rewrite <-Z.add_assoc;exact Exec. }
   assert (Map':loaded u (slide+(pc+size i)) tail).
   { intros j J;rewrite Mem;unfold size;rewrite Z.add_assoc;exact (loaded_suffix _ _ _ _ Map j J). }
   assert (Read':forall a,load 8 u a=read a).
   { intro a;rewrite <-Read;apply Memory.load_ext;intros;apply Mem. }
   destruct (IH (pc+size i) tail u _ read Rest Map' ltac:(unfold size;lia) ltac:(unfold size;lia) At Read' U)
     as (t & Run & [Mem' [ZF' [CF' G']]] & End & Final).
   exists t;split;[cbn [Step.run length];now rewrite One|split;[|split;[|exact Final]]].
   + unfold registers_only;rewrite ZF',CF',ZF,CF;repeat split;intros;[now rewrite Mem',Mem|now rewrite G',Gs].
   + rewrite End,length_app,Nat2Z.inj_add;unfold size;f_equal;ring.
Qed.

(* Every qword the listing reads is readable where it is mapped. *)
Definition literals_readable read slide pc ops :=
 Forall (fun a=>G.span_ok read (w64(slide+a)) 8=true) (targets pc ops).

Lemma operand_allowed read slide next c i : valid i=true ->
 Forall (fun a=>G.span_ok read (w64(slide+a)) 8=true) (target next i) ->
 Permissions.data_allowed read c (slide+next) i.
Proof.
 intros Valid Safe;destruct (valid_source i next Valid) as (f & Src & <-).
 destruct Src as [[] d g a [b|target]| | |[] x| | |];
 unfold Permissions.data_allowed;cbn [Compare cmp_instr Union Xor MoveImm Splat Add Blend G.operand_reads In];try contradiction.
 all: apply Permissions.single_span;apply Forall_inv in Safe;rewrite resolved in Safe;
   unfold ea;replace (slide+next+(-next+target)) with (slide+target) by ring;exact Safe.
Qed.

Local Lemma from_lanes read fetch pol slide ops : forall pc code vs c t,
 assemble ops=Some code -> literals_readable read slide pc ops ->
 loaded c (slide+pc) code -> 0<=slide+pc -> slide+pc+Z.of_nat(length code)<=2^64 ->
 (forall j,(j<length code)%nat -> fetch (slide+pc+Z.of_nat j)=true) ->
 agrees c vs -> rip c=w64(slide+pc) -> Step.run pol (length ops) c=Some t ->
 G.run (G.Permissions fetch read) pol (length ops) c=Some t.
Proof.
 induction ops as [|i ops IH];intros pc code vs c t Asm Safe Map Lo Hi Text A PC Raw;[exact Raw|].
 destruct (assemble_cons _ _ _ Asm) as (Valid & tail & Rest & ->).
 set (after:=pc+size i) in *.
 unfold literals_readable in Safe;cbn [targets] in Safe;fold after in Safe.
 apply Forall_app in Safe as [Head More]. rewrite length_app,Nat2Z.inj_add in Hi.
 pose proof (valid_core _ Valid) as V.
 pose proof (proj1 (encode_length _ V)) as Nonempty.
 assert (At:rip c=slide+pc) by (rewrite PC;apply w64_small;lia).
 assert (Permit:G.permitted (G.Permissions fetch read) c (length(encode i)) i=true).
 { unfold G.permitted;rewrite At;apply andb_true_iff;split.
   - apply Permissions.span_checked;split;[exact Lo|split;[lia|intros j J;apply Text;rewrite length_app;lia]].
   - apply forallb_forall;intros [x n] Member. rewrite <-Z.add_assoc in Member;exact (operand_allowed _ _ _ _ _ Valid Head _ _ Member). }
 destruct (operation slide after i pol c vs (load 8 c) Valid (fun _=>eq_refl) A) as (u & Exec & Next & [Mem _] & U).
 cbn [length Step.run] in Raw;rewrite (step_encoded pol c _ _ _ V Map At),<-Z.add_assoc in Raw;
   change (pc+Z.of_nat(length(encode i))) with after in Raw;rewrite Exec in Raw.
 cbn [length G.run];rewrite (Permissions.checked_encoded _ _ _ _ _ _ V Map At Permit),<-Z.add_assoc;
   change (pc+Z.of_nat(length(encode i))) with after;rewrite Exec.
 eapply (IH after tail _ u t Rest More);[| unfold after,size;lia|unfold after,size;lia| |exact U| |exact Raw].
 - intros j J;rewrite Mem. unfold after,size;rewrite Z.add_assoc;apply (loaded_suffix _ _ _ _ Map j J).
 - intros j J;unfold after,size;rewrite !Z.add_assoc,<-Z.add_assoc,<-Nat2Z.inj_add;apply Text;rewrite length_app;lia.
 - exact Next.
Qed.

(* The block's execution and its permission check in one statement. *)
Theorem execute read fetch pol slide pc ops code c :
 assemble ops=Some code -> literals_readable read slide pc ops ->
 loaded c (slide+pc) code -> 0<=slide+pc -> slide+pc+Z.of_nat(length code)<=2^64 ->
 (forall j,(j<length code)%nat -> fetch (slide+pc+Z.of_nat j)=true) -> rip c=w64(slide+pc) ->
 exists t,G.run (G.Permissions fetch read) pol (length ops) c=Some t /\
   registers_only c t /\ rip t=w64(slide+pc+Z.of_nat(length code)) /\
   agrees t (lanes_after slide (load 8 c) pc ops (lanes_of c)).
Proof.
 intros Asm Literals Map Lo Hi Fetch PC.
 destruct (block slide pol ops pc code c (lanes_of c) (load 8 c) Asm Map Lo Hi PC (fun _=>eq_refl) (agrees_lanes c))
   as (t & Run & Kept & End & Final).
 exists t;split;[|auto].
 exact (from_lanes read fetch pol slide ops pc code (lanes_of c) c t Asm Literals Map Lo Hi Fetch (agrees_lanes c) PC Run).
Qed.
