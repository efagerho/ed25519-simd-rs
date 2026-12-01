From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.LinkedCalls
 sym.cursors.WordSemantics sym.regions.WordBounds core.theory.WriteTrace sym.regions.MemoryGeometry.
From Machine.core Require Instr.
Import ListNotations. Local Open Scope Z_scope.

Definition line := (nat*Instr.instr)%type.
Definition width (ops:list line) := fold_right (fun op n => Z.of_nat (fst op)+n) 0 ops.
Fixpoint decoded text off (ops:list line) : Prop := match ops with
 | []=>True | (n,op)::rest=>ScalarBytes.decode (skipn (Z.to_nat off) text)=Some(n,op) /\
                            decoded text (off+Z.of_nat n) rest end.

(* This certificate recognizes sequential instructions that leave RSP intact.
   Its only writable operands are fixed offsets in the supplied stack frame.
   The unconstrained machine step is the one used to execute each instruction. *)
Definition slot low capacity disp bytes := (low<=?disp)&&(disp+bytes<=?capacity).
Definition local low capacity op := match op with
 | Instr.VINSERTI64X4 _ _ (Instr.Mem _ None _) _
 | Instr.VBIN (Instr.VPUNPCKLQDQ | Instr.VPUNPCKHQDQ) _ O false _ (Instr.VReg _)
 | Instr.VSHUFI64X2 _ _ _ _=>true
 | Instr.VMOVDQUy _ _=>summarized op
 | Instr.VMOVstore false (Instr.Mem b None dd) O _=>Nat.eqb (gn b) 4 && slot low capacity (disp_x64 dd) 64
 | Instr.MOVmr Instr.W64 (Instr.Mem b None dd) _=>Nat.eqb (gn b) 4 && slot low capacity (disp_x1 dd) 8
 | Instr.MOVrr Instr.W64 r _ | Instr.LEA r (Instr.Mem _ _ _) | Instr.MOVrm Instr.W64 r (Instr.Mem _ _ _)
 | Instr.ALUri Instr.Add Instr.W64 r _ _=>negb (Nat.eqb (gn r) 4)
 | _=>false end.

Lemma changed_elsewhere s r v : Nat.eqb r 4=false -> regs (set s r v) 4%nat=regs s 4%nat.
Proof. unfold set,set_regs,Instructions.put;cbn;intros ->;reflexivity. Qed.
Lemma inside base low cap d n : 0<=low -> fits64 base cap -> 0<n -> slot low cap d n=true ->
 word (base+d)=base+d /\ forall x,base+d<=x<base+d+n -> base+low<=x<base+cap.
Proof.
 unfold fits64,slot;intros Low [L H] N B;apply Bool.andb_true_iff in B as [A E];
 apply Z.leb_le in A,E;split;[apply word_fits;unfold word64|];lia.
Qed.
Lemma next low cap base origin off n op s carry : local low cap op=true -> 0<=low -> fits64 base cap ->
 regs s 4%nat=base -> exists t c ws,
 step origin off n op s carry=Some(State (Running (off+Z.of_nat n)) t c,ws) /\
 regs t 4%nat=base /\ confined (fun x=>base+low<=x<base+cap) ws.
Proof.
 intros Valid Low Fit SP;rewrite step_interpret;revert Valid;
 unfold interpret;forms_with ltac:(cbn [interpret_at local summarized]) op;intro Valid;try discriminate;
 try solve [apply Bool.negb_true_iff in Valid;do 3 eexists;split;[reflexivity|];
   split;[rewrite <- SP;apply changed_elsewhere,Valid|constructor]];
 try solve [do 3 eexists;split;[reflexivity|split;[exact SP|constructor]]];
 try solve [apply Bool.negb_true_iff in Valid;rewrite Valid;
   do 3 eexists;split;[reflexivity|split;[exact SP|constructor]]].
 all: apply Bool.andb_true_iff in Valid as [B V];apply Nat.eqb_eq in B;
   match type of V with slot _ _ ?d ?k=true=>
     destruct (inside _ _ _ d k Low Fit ltac:(lia) V) as [Addr Bounds] end;
   do 3 eexists;(split;[reflexivity|split;[exact SP|]]);
   (constructor;[|constructor]);intros x X;apply Bounds;
   unfold touches in X;cbn [address size qword vector effective scaled_index] in X;
   rewrite B,SP,?Z.add_0_r,Addr in X;exact X.
Qed.

Theorem sequence origin text low cap base ops : 0<=low -> fits64 base cap ->
 forallb (fun p=>local low cap (snd p)) ops=true ->
 forall off s carry, 0<=off -> decoded text off ops -> regs s 4%nat=base ->
 exists t c ws, run (length ops) (ScalarBytes.fetch origin text) (State (Running off) s carry)=
                Some(State (Running (off+width ops)) t c,ws) /\
 regs t 4%nat=base /\ confined (fun x=>base+low<=x<base+cap) ws.
Proof.
 intros Low Fit;induction ops as [|[n op] rest IH];intros All off s carry O Bytes SP.
 - exists s,carry,[];cbn [width fold_right];rewrite Z.add_0_r;repeat split;auto;constructor.
 - apply Bool.andb_true_iff in All as [Valid All]. destruct Bytes as [D Rest].
   destruct (next _ _ _ origin off n _ _ carry Valid Low Fit SP) as [mid [cf [own [One [M W]]]]].
   destruct (IH All (off+Z.of_nat n) _ cf ltac:(lia) Rest M) as [t [c [ws [Steps [T Safe]]]]].
   exists t,c,(own++ws);split;[|split;[exact T|apply Forall_app;auto]].
   cbn [length run];unfold ScalarBytes.fetch at 1;cbn [loc cpu_state ScalarBytes.cf].
   cbn [snd] in One. rewrite (proj2 (Z.ltb_ge _ _) O),D,One,Steps.
   cbn [option_map width fold_right fst] in *;now rewrite Z.add_assoc.
Qed.

Lemma prefix_decoded text a xs : forall ys, decoded text a (xs++ys) ->
 decoded text a xs /\ decoded text (a+width xs) ys.
Proof.
 revert a;induction xs as [|[n op] xs IH];intros a ys B.
 - cbn [width fold_right decoded];rewrite Z.add_0_r;split;[exact I|exact B].
 - destruct B as [D B]. destruct (IH (a+Z.of_nat n) ys B) as [L R].
   split;[split;assumption|]. cbn [width fold_right fst] in R|-*;now rewrite Z.add_assoc.
Qed.

(* A fixed frame may carry live caller registers across many stores.
   Check register destinations independently of the memory footprint. *)
Definition keeps (r:nat) op := match op with
 | Instr.MOVrr Instr.W64 d _ | Instr.LEA d (Instr.Mem _ _ _) | Instr.MOVrm Instr.W64 d (Instr.Mem _ _ _)
 | Instr.ALUri Instr.Add Instr.W64 d _ _=>negb (Nat.eqb (gn d) r)
 | Instr.MOVmr Instr.W64 (Instr.Mem _ _ _) _ | Instr.VMOVstore false (Instr.Mem _ None _) O _
 | Instr.VINSERTI64X4 _ _ (Instr.Mem _ None _) _
 | Instr.VBIN (Instr.VPUNPCKLQDQ | Instr.VPUNPCKHQDQ) _ O false _ (Instr.VReg _)
 | Instr.VSHUFI64X2 _ _ _ _=>true
 | Instr.VMOVDQUy _ _=>summarized op
 | _=>false end.

Lemma kept_step origin off n op s c t ws r : keeps r op=true ->
 step origin off n op s c=Some(t,ws) -> regs (cpu_state t) r=regs s r /\ loc t=Running(off+Z.of_nat n).
Proof.
 rewrite step_interpret;unfold interpret;forms_with ltac:(cbn [interpret_at keeps summarized]) op;try discriminate;intros K S;
 try (apply Bool.negb_true_iff in K;try rewrite K in S);
 injection S as <- <-;split;try reflexivity;
 cbn [cpu_state with_zf set set_regs regs];unfold Instructions.put;now rewrite K.
Qed.

Lemma kept_sequence origin text r ops : forall off s c t ws, 0<=off -> decoded text off ops ->
 forallb (fun p=>keeps r (snd p)) ops=true ->
 run (length ops) (ScalarBytes.fetch origin text) (State (Running off) s c)=Some(t,ws) ->
 regs (cpu_state t) r=regs s r.
Proof.
 induction ops as [|[n op] ops IH];intros off s c t ws O D K R.
 - injection R as <- _;reflexivity.
 - destruct D as [D Ds];apply Bool.andb_true_iff in K as [K Ks].
   cbn [length run] in R;unfold ScalarBytes.fetch at 1 in R;cbn [loc cpu_state ScalarBytes.cf] in R.
   rewrite (proj2 (Z.ltb_ge _ _) O),D in R.
   destruct (step origin off n op s c) as [[mid own]|] eqn:M;try discriminate.
   destruct (run _ _ mid) as [[last tail]|] eqn:T;try discriminate;injection R as <- _.
   destruct (kept_step _ _ _ _ _ _ _ _ _ K M) as [G Fall].
   destruct mid as [pc m cf];cbn [loc cpu_state] in Fall,G;subst pc.
   rewrite (IH (off+Z.of_nat n) _ _ _ _ ltac:(lia) Ds Ks T);exact G.
Qed.
