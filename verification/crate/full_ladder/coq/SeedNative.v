(* The seed between the first staging call and the top digit pair. Each
   instruction is the core form of one [Seed] operation, and every qword lane
   of the run follows [Seed.step]: registers, RAX and the twenty output rows
   at RBX. The staged rows at RSP are its input and stay unchanged. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine Require sym.assembly.Instructions sym.assembly.Kernel sym.assembly.VectorMoves sym.assembly.QwordRegister.
From Ed25519Simd.FullLadder Require LinkedBytes Seed.
Import ListNotations. Local Open Scope Z_scope.
Local Notation code:=LinkedBytes.symbol_bytes.

Definition ins op : instr := match op with
 | Seed.Imm wide v=>if wide then MOVri64 RAX v else MOVri32 RAX v
 | Seed.Broadcast d=>VPBROADCASTQr d RAX | Seed.Vec i=>i
 | Seed.ReadRow d b i=>VectorMoves.Row false d b (64*Z.of_nat i)
 | Seed.AddRow d a b i=>QwordRegister.MemoryArithmetic false d a b (64*Z.of_nat i)
 | Seed.StoreRow b i r=>VectorMoves.Row true r b (64*Z.of_nat i) end.
Definition width op:=length (Seed.encode op).
Definition line op : instruction:=(width op,ins op).
Fixpoint finish off ops:=match ops with []=>off | op::rest=>finish (off+Z.of_nat(width op)) rest end.

Lemma decoded : decode_block (length Seed.code) [(0,code)] 54=Some (map line Seed.code).
Proof. vm_compute;reflexivity. Qed.
Lemma valid : forallb Seed.valid Seed.code=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ends : finish 54 Seed.code=768.
Proof. vm_compute;reflexivity. Qed.

Section Lanes.
Variables (perm:G.permissions) (pol:policy) (o pt base:Z) (c0:state).
Hypotheses (ptr:reg c0 RBX=pt) (stack:reg c0 RSP=base)
 (pt_aligned:pt mod 64=0) (base_aligned:base mod 64=0)
 (pt_fit:0<=pt /\ pt+1280<=2^64) (base_fit:0<=base /\ base+1280<=2^64)
 (apart:pt+1280<=base \/ base+1280<=pt)
 (read_pt:forall x,pt<=x<pt+1280 -> G.readable perm x=true)
 (read_base:forall x,base<=x<base+1280 -> G.readable perm x=true)
 (write_pt:forall x,pt<=x<pt+1280 -> writable pol x=true).

Definition input j i:=load 8 c0 (base+64*Z.of_nat i+8*Z.of_nat j).
Definition initial j:=Seed.Lane (reg c0 RAX) (fun z=>lane c0 z j) (fun i=>load 8 c0 (pt+64*Z.of_nat i+8*Z.of_nat j)).

Record tracks (L:nat->Seed.lane) t : Prop := {
 rax_value : forall j,(j<8)%nat -> reg t RAX=Seed.rax (L j);
 lanes : forall j z,(j<8)%nat -> lane t z j=Seed.reg (L j) z;
 rows : forall j i,(j<8)%nat -> (i<20)%nat -> load 8 t (pt+64*Z.of_nat i+8*Z.of_nat j)=Seed.out (L j) i;
 kept : forall g,g<>RAX -> reg t g=reg c0 g;
 outside : forall x,~(pt<=x<pt+1280) -> byte t x=byte c0 x
}.

Lemma start : tracks initial c0.
Proof. constructor;reflexivity || (intros;reflexivity). Qed.

Local Lemma row_ea t g b i next : reg t g=b -> (i<20)%nat -> 0<=b /\ b+1280<=2^64 ->
 ea t 64 next (Mem g None (Encode.disp_for 64 g (64*Z.of_nat i)))=b+64*Z.of_nat i.
Proof. intros R I F;cbn [ea];rewrite disp_value_for,R,Z.add_0_r by lia;apply w64_small;lia. Qed.
Local Lemma row_aligned b i : b mod 64=0 -> (b+64*Z.of_nat i) mod 64=0.
Proof. intro A;rewrite Z.mul_comm,Z.mod_add,A by lia;reflexivity. Qed.

Lemma one op next L t : Seed.valid op=true -> tracks L t ->
 spans (G.readable perm) (G.operand_reads t (ins op) next) /\
 exists u,exec pol (ins op) next t=Some u /\ rip u=w64 next /\ tracks (fun j=>Seed.step (input j) (L j) op) u.
Proof.
 intros V T;pose proof (kept _ _ T RSP ltac:(discriminate)) as SP;pose proof (kept _ _ T RBX ltac:(discriminate)) as BX.
 rewrite stack in SP;rewrite ptr in BX.
 destruct op as [w v|d|v|d b i|d a b i|b i r];cbn [Seed.valid] in V.
 - split;[destruct w;exact I|];destruct w;eexists;(split;[reflexivity|split;[reflexivity|]]);
   apply andb_true_iff in V as [Lo Hi];apply Z.leb_le in Lo;apply Z.ltb_lt in Hi;
   constructor;intros;cbn [Seed.step Seed.rax Seed.reg Seed.out];
   rewrite ?reg_with_pc,?lane_with_pc,?load_with_pc,?byte_with_pc,?lane_set_reg,?load_set_reg,?byte_set_reg;
   try solve [apply (lanes _ _ T);assumption|apply (rows _ _ T);assumption|apply (outside _ _ T);assumption].
   + rewrite reg_set_reg_same,w64_idem;apply w64_small;lia.
   + rewrite reg_set_reg_other by congruence;apply (kept _ _ T);assumption.
   + rewrite reg_set_reg_same;unfold trunc;rewrite Z.mod_small by lia;apply w64_small;lia.
   + rewrite reg_set_reg_other by congruence;apply (kept _ _ T);assumption.
 - split;[exact I|];eexists;split;[reflexivity|split;[reflexivity|]].
   constructor;intros;cbn [Seed.step Seed.rax Seed.reg Seed.out];
   rewrite ?reg_with_pc,?lane_with_pc,?load_with_pc,?byte_with_pc,?reg_set_vec,?load_set_vec,?byte_set_vec;
   try solve [apply (rax_value _ _ T);assumption|apply (rows _ _ T);assumption|apply (outside _ _ T);assumption|
     apply (kept _ _ T);assumption].
   rewrite lane_set_vec;unfold Instructions.put;rewrite (Nat.eqb_sym z d);destruct (Nat.eqb d z);
   [rewrite w64_reg;apply (rax_value _ _ T);assumption|apply (lanes _ _ T);assumption].
 - destruct (Instructions.reads v) eqn:R;[|discriminate].
   destruct (Kernel.step_kernel pol next t v V) as (u & E & [G [K [Z [C B]]]] & P & L').
   split.
   + destruct (Instructions.encodable_shape v V);try exact I;discriminate.
   + exists u;split;[exact E|split;[exact P|]].
     constructor;intros;cbn [Seed.step Seed.rax Seed.reg Seed.out].
     * rewrite G;apply (rax_value _ _ T);assumption.
     * rewrite L';unfold Instructions.put;destruct (Nat.eqb _ z);[|apply (lanes _ _ T);assumption].
       apply Instructions.bits_reads;[rewrite R;intros ? ? []|intro r;apply (lanes _ _ T);assumption].
     * rewrite <-(rows _ _ T j i) by assumption;apply load_ext;intros;apply B.
     * rewrite G;apply (kept _ _ T);assumption.
     * rewrite B;apply (outside _ _ T);assumption.
 - repeat rewrite andb_true_iff in V;destruct V as [[D Four] Ri];apply Nat.eqb_eq in Four;subst b;apply Nat.ltb_lt in Ri.
   assert (A:forall next,ea t 64 next (Mem RSP None (Encode.disp_for 64 RSP (64*Z.of_nat i)))=base+64*Z.of_nat i)
     by (intros;apply row_ea;lia).
   split.
   + cbn [ins VectorMoves.Row VectorMoves.core_mem G.operand_reads Nat.eqb spans tuple];split;[|exact I].
     change (Instructions.gpr_nat 4) with RSP;rewrite A.
     apply (span_range _ base (base+1280));[exact read_base|lia..].
   + eexists;split;[cbn [ins VectorMoves.Row VectorMoves.core_mem exec tuple];change (Instructions.gpr_nat 4) with RSP;
       rewrite A,row_aligned by exact base_aligned;reflexivity|split;[reflexivity|]].
     constructor;intros;cbn [Seed.step Seed.rax Seed.reg Seed.out Nat.eqb];
     rewrite ?reg_with_pc,?lane_with_pc,?load_with_pc,?byte_with_pc,?reg_set_vec,?load_set_vec,?byte_set_vec;
     try solve [apply (rax_value _ _ T);assumption|apply (rows _ _ T);assumption|apply (outside _ _ T);assumption|
       apply (kept _ _ T);assumption].
     rewrite lane_set_vec;unfold Instructions.put;rewrite (Nat.eqb_sym z d);destruct (Nat.eqb d z);
     [|apply (lanes _ _ T);assumption].
     rewrite masked_all;unfold vload;rewrite w64_load8.
     replace (base+64*Z.of_nat i+8*Z.of_nat j) with (base+64*Z.of_nat i+8*Z.of_nat j) by ring.
     apply load_ext;intros k K;apply (outside _ _ T);lia.
 - repeat rewrite andb_true_iff in V;destruct V as [[[D Ar] Which] Ri];apply Nat.ltb_lt in Ri.
   assert (Src:forall nx j,(j<8)%nat -> exists g,
     ins (Seed.AddRow d a b i)=VBIN VPADDQ d 0 false a (VMem (Mem g None (Encode.disp_for 64 g (64*Z.of_nat i)))) /\
     vload t (ea t 64 nx (Mem g None (Encode.disp_for 64 g (64*Z.of_nat i)))) j=
       (if Nat.eqb b 3 then Seed.out (L j) else input j) i /\
     G.span_ok (G.readable perm) (ea t 64 nx (Mem g None (Encode.disp_for 64 g (64*Z.of_nat i)))) 64=true).
   { intros nx j J;apply orb_true_iff in Which as [B|B];apply Nat.eqb_eq in B;subst b;cbn [Nat.eqb].
     - exists RBX;split;[reflexivity|];rewrite (row_ea t RBX pt) by (assumption || lia);split.
       + unfold vload;rewrite <-(rows _ _ T j i) by assumption;f_equal;lia.
       + apply (span_range _ pt (pt+1280));[exact read_pt|lia..].
     - exists RSP;split;[reflexivity|];rewrite (row_ea t RSP base) by (assumption || lia);split.
       + unfold vload;apply load_ext;intros k K;apply (outside _ _ T);lia.
       + apply (span_range _ base (base+1280));[exact read_base|lia..]. }
   destruct (Src next 0%nat ltac:(lia)) as (g & Eq & _ & Span).
   rewrite Eq;split;[cbn [G.operand_reads spans tuple];split;[exact Span|exact I]|].
   eexists;split;[reflexivity|split;[reflexivity|]].
   constructor;intros;cbn [Seed.step Seed.rax Seed.reg Seed.out];
   rewrite ?reg_with_pc,?lane_with_pc,?load_with_pc,?byte_with_pc,?reg_set_vec,?load_set_vec,?byte_set_vec;
   try solve [apply (rax_value _ _ T);assumption|apply (rows _ _ T);assumption|apply (outside _ _ T);assumption|
     apply (kept _ _ T);assumption].
   rewrite lane_set_vec;unfold Instructions.put;rewrite (Nat.eqb_sym z d);destruct (Nat.eqb d z);
   [|apply (lanes _ _ T);assumption].
   destruct (Src next j H) as (g' & Eq' & Val & _);rewrite Eq in Eq';injection Eq' as <-.
   cbn [masked enabled Step.selected vsrc_value vbin_lane Nat.eqb orb tuple];rewrite w64_vpaddq,Val,(lanes _ _ T) by assumption.
   destruct (Nat.eqb b 3);reflexivity.
 - repeat rewrite andb_true_iff in V;destruct V as [[Three Ri] R];apply Nat.eqb_eq in Three;subst b;apply Nat.ltb_lt in Ri.
   assert (A:forall next,ea t 64 next (Mem RBX None (Encode.disp_for 64 RBX (64*Z.of_nat i)))=pt+64*Z.of_nat i)
     by (intros;apply row_ea;lia).
   assert (Allowed:permitted pol (pt+64*Z.of_nat i) 64=true) by (apply (permitted_range pol pt (pt+1280));[exact write_pt|lia..]).
   split;[exact I|].
   eexists;split;[cbn [ins VectorMoves.Row VectorMoves.core_mem exec tuple];change (Instructions.gpr_nat 3) with RBX;
     rewrite A,row_aligned by exact pt_aligned;cbn [andb negb Nat.eqb any_qword orb];
     rewrite (store_stored _ _ _ _ _ Allowed);reflexivity|split;[reflexivity|]].
   constructor;intros;cbn [Seed.step Seed.rax Seed.reg Seed.out];
   rewrite ?reg_with_pc,?lane_with_pc,?load_with_pc,?byte_with_pc,?reg_stored,?lane_stored;
   try solve [apply (rax_value _ _ T);assumption|apply (lanes _ _ T);assumption|apply (kept _ _ T);assumption].
   + unfold Instructions.put;destruct (Nat.eqb_spec i i0) as [<-|N].
     * replace (pt+64*Z.of_nat i+8*Z.of_nat j) with ((pt+64*Z.of_nat i)+8*Z.of_nat j) by ring.
       rewrite load_stored_lane,w64_lane by assumption;apply (lanes _ _ T);assumption.
     * rewrite load_stored_out;[apply (rows _ _ T);assumption|].
       destruct (Nat.lt_ge_cases i0 i);[left|right];lia.
   + rewrite byte_stored_out by lia;apply (outside _ _ T);assumption.
Qed.

Lemma walk_ops ops : forall off L t,forallb Seed.valid ops=true -> rip t=w64(o+off) -> tracks L t ->
 walk (G.readable perm) pol o off (map line ops)
   (fun u=>rip u=w64(o+finish off ops) /\ tracks (fun j=>fold_left (Seed.step (input j)) ops (L j)) u) t.
Proof.
 induction ops as [|op ops IH];intros off L t V PC T;[exact (conj PC T)|].
 cbn [forallb] in V;apply andb_true_iff in V as [V Vs].
 destruct (one op (o+(off+Z.of_nat(width op))) L t V T) as [Span (u & E & P & U)].
 split;[exact Span|];cbn [map line fst snd];rewrite E;cbn [after].
 exact (IH _ _ u Vs P U).
Qed.
End Lanes.

Section Block.
Variables (perm:G.permissions) (pol:policy) (o:Z).
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64)
 (ro:forall j,(j<length code)%nat -> writable pol (o+Z.of_nat j)=false)
 (text:forall j,(j<length code)%nat -> G.executable perm (o+Z.of_nat j)=true).

Theorem seeded c pt base : loaded c o code -> rip c=w64(o+54) -> reg c RBX=pt -> reg c RSP=base ->
 pt mod 64=0 -> base mod 64=0 -> 0<=pt /\ pt+1280<=2^64 -> 0<=base /\ base+1280<=2^64 ->
 pt+1280<=base \/ base+1280<=pt ->
 (forall x,pt<=x<pt+1280 -> G.readable perm x=true) -> (forall x,base<=x<base+1280 -> G.readable perm x=true) ->
 (forall x,pt<=x<pt+1280 -> writable pol x=true) ->
 exists t,G.run perm pol (length Seed.code) c=Some t /\ rip t=w64(o+768) /\
 tracks pt c (fun j=>Seed.execute (input base c j) (initial pt c j)) t.
Proof.
 intros Map PC BX SP PA BA PF BF Apart RP RB WP.
 eapply walk_symbol;[exact Map|exact fit|exact ro|exact text|exact decoded|now rewrite length_map|exact PC|].
 rewrite <-ends;exact (walk_ops perm pol o pt base c BX SP PA BA PF BF Apart RP RB WP Seed.code 54 _ c valid PC (start _ _)).
Qed.
End Block.
