From Machine.core Require Bits.
From Machine.core Require Step.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.assembly.ProgramLayout sym.assembly.VectorMoves sym.regions.WordBounds
 sym.cursors.WordSemantics sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.regions.ByteMemory sym.regions.FlatMemory.
From Machine Require sym.cursors.ScalarBytes sym.cursors.ScalarWords sym.cursors.Correspond sym.masks.MaskTransfer.
From Machine.core Require State Instr Encode.
From Machine.core.theory Require Basics.
Import ListNotations. Local Open Scope Z_scope.

Definition mask_qword (bits:nat->bool) (lane:nat) :=
 read_word (fun i=>if bits (8*lane+Z.to_nat i)%nat then 255 else 0) 0.
Notation abs_byte := Step.abs_byte (only parsing).
Definition abs_qword x:=read_word (fun i=>abs_byte (word_byte x i)) 0.
Lemma abs_byte_range x : 0<=x<256 -> 0<=abs_byte x<256.
Proof. unfold abs_byte;destruct (Z.ltb_spec x 128);lia. Qed.
Lemma mask_memory (bits:nat->bool) lane : byte_memory (fun i=>if bits (8*lane+Z.to_nat i)%nat then 255 else 0).
Proof. intros i;destruct (bits _);lia. Qed.
Lemma abs_memory x : byte_memory (fun i=>abs_byte (word_byte x i)).
Proof. intro i;apply abs_byte_range,word_byte_bound. Qed.
Lemma abs_mask_byte bits lane j : (j<8)%nat ->
 word_byte (abs_qword (mask_qword bits lane)) (Z.of_nat j)=Z.b2z(bits (8*lane+j)%nat).
Proof.
 intro J;unfold abs_qword,mask_qword;rewrite read_word_byte by (apply abs_memory || lia).
 rewrite Z.add_0_l,read_word_byte by (apply mask_memory || lia).
 rewrite Z.add_0_l,Nat2Z.id;destruct (bits _);reflexivity.
Qed.

(* Straight-line, store-free instructions on the architectural predicate bank.
   A masked vector destination merges inactive lanes with its old value.
   Each operation names one core instruction. *)
Definition Invert d a := Instr.KNOTW d a.
Definition Exclusive d a b := Instr.KBIN Instr.KXOR d a b.
Definition XnorWord d a b := Instr.KBIN Instr.KXNOR d a b.
Definition AndWord d a b := Instr.KBIN Instr.KAND d a b.
Definition FromGpr d r := Instr.KMOVWkr d (gpr_nat r).
Definition LoadRow d k base offset := Instr.VMOV true d k false (Instr.VMem (core_mem 64 base offset)).
Definition ZeroRow d k base disp := Instr.VMOV false d k true (Instr.VMem (core_mem 64 base disp)).
Definition Subtract d k a b := Instr.VBIN Instr.VPSUBQ d k false a (Instr.VReg b).
Definition AddQ d k a b := Instr.VBIN Instr.VPADDQ d k false a (Instr.VReg b).
Definition BroadcastGpr d r := Instr.VPBROADCASTQr d (gpr_nat r).
Definition MaskBytes d k := Instr.VPMOVM2B d k.
Definition AbsBytes d a := Instr.VPABSB d a.
Definition WidenBytes d base disp := Instr.VPMOVZXBQ d (core_mem 8 base disp).
Definition TestQ k a b := Instr.VPTESTMQ k a (Instr.VReg b).
Definition TestBytes k a b := Instr.VPTESTMB k a b.
Definition GatherQ d k index disp := Instr.VPGATHERQQ d k index disp.
Definition LoadLowQ d base disp := Instr.VMOVQload d (core_mem 1 base disp).
Definition AndNotXmm d a b := Instr.VPANDNx d a b.
(* A RIP-relative operand is a displacement from the end of the instruction.
   These two take their target and the address [pc] they are placed at,
   both as offsets from one origin. *)
Definition rip_instr pc target (mk:Z->Instr.instr) :=
 mk (target-(pc+Z.of_nat(length(Encode.encode(mk 0))))).
Definition TestBroadcast d a target pc :=
 rip_instr pc target (fun t=>Instr.VPTESTMQ d a (Instr.VBcst (Instr.RipRel t))).
Definition WidenWords d target pc := rip_instr pc target (fun t=>Instr.VPMOVZXWQ d (Instr.RipRel t)).

(* The supported forms of core-valid instructions. The two VEX forms are
   those of the two-byte prefix: the register in ModRM.rm is below 8. *)
Definition supported i := match i with
 | Instr.KNOTW _ _ | Instr.KBIN Instr.KXOR _ _ _ | Instr.KBIN Instr.KXNOR _ _ _ | Instr.KBIN Instr.KAND _ _ _
 | Instr.KMOVWkr _ _ | Instr.VPBROADCASTQr _ _ | Instr.VPMOVM2B _ _ | Instr.VPABSB _ _
 | Instr.VMOV true _ _ false (Instr.VMem (Instr.Mem _ None _))
 | Instr.VMOV false _ _ true (Instr.VMem (Instr.Mem _ None _))
 | Instr.VBIN Instr.VPSUBQ _ _ false _ (Instr.VReg _) | Instr.VBIN Instr.VPADDQ _ _ false _ (Instr.VReg _)
 | Instr.VPTESTMQ _ _ (Instr.VBcst (Instr.RipRel _)) | Instr.VPTESTMQ _ _ (Instr.VReg _) | Instr.VPTESTMB _ _ _
 | Instr.VPMOVZXWQ _ (Instr.RipRel _) | Instr.VPMOVZXBQ _ (Instr.Mem _ None _)
 | Instr.VPGATHERQQ _ _ _ _=>true
 | Instr.VMOVQload _ (Instr.Mem b None _)=>(ScalarBytes.gn b<?8)%nat
 | Instr.VPANDNx _ _ b=>(b<?8)%nat
 | _=>false end.
Definition valid i := supported i && Instr.valid i.

Definition set_mask (ks:MaskTransfer.bank) d n f:=put ks d (fun j=>(j<?n)%nat && f j).
Definition merge s (ks:MaskTransfer.bank) d k f:=ScalarBytes.vector_dest s d (fun j=>
 if Step.selected k (ks k j) then f j else vectors s j d).
(* [next] is the offset of the end of the instruction from [origin]. An
   instruction outside the supported forms has no result. *)
Definition step origin next s (ks:MaskTransfer.bank) i : option (cpu*MaskTransfer.bank) :=
 let g:=ScalarBytes.gn in let literal t:=word(origin+(next+t)) in match i with
 | Instr.KNOTW d a=>Some(s,set_mask ks d 16 (fun j=>negb(ks a j)))
 | Instr.KBIN Instr.KXOR d a b=>Some(s,set_mask ks d 16 (fun j=>xorb (ks a j) (ks b j)))
 | Instr.KMOVWkr d r=>Some(s,set_mask ks d 16 (fun j=>Z.testbit (regs s (g r)) (Z.of_nat j)))
 | Instr.VPTESTMQ d a (Instr.VBcst (Instr.RipRel t))=>let rhs:=read_word (mem s) (literal t) in
    Some(s,set_mask ks d 8 (fun j=>negb (Z.land (vectors s j a) rhs=?0)))
 | Instr.VMOV true d k false (Instr.VMem (Instr.Mem b None dd))=>let off:=Step.disp_value 64 dd in
    if (word(regs s (g b)+off) mod 64=?0) then
    Some(merge s ks d k (fun j=>ScalarBytes.vector_load s j (g b) off),ks) else None
 | Instr.VBIN Instr.VPSUBQ d k false a (Instr.VReg b)=>
    Some(merge s ks d k (fun j=>Bits.vpsubq (vectors s j a) (vectors s j b)),ks)
 | Instr.VPBROADCASTQr d r=>Some(ScalarBytes.vector_dest s d (fun _=>regs s (g r)),ks)
 | Instr.VPMOVZXWQ d (Instr.RipRel t)=>
    Some(ScalarBytes.vector_dest s d (fun j=>read_le 2 (mem s) (literal t+2*Z.of_nat j)),ks)
 | Instr.VBIN Instr.VPADDQ d k false a (Instr.VReg b)=>
    Some(merge s ks d k (fun j=>Bits.vpaddq (vectors s j a) (vectors s j b)),ks)
 | Instr.VPMOVM2B d k=>Some(ScalarBytes.vector_dest s d (mask_qword (ks k)),ks)
 | Instr.VPABSB d a=>Some(ScalarBytes.vector_dest s d (fun j=>abs_qword (vectors s j a)),ks)
 | Instr.VPMOVZXBQ d (Instr.Mem b None dd)=>
    Some(ScalarBytes.vector_dest s d (fun j=>mem s (word(regs s (g b)+Step.disp_value 8 dd)+Z.of_nat j)),ks)
 | Instr.VPTESTMQ k a (Instr.VReg b)=>
    Some(s,set_mask ks k 8 (fun j=>negb (Z.land (vectors s j a) (vectors s j b)=?0)))
 | Instr.VPTESTMB k a b=>Some(s,set_mask ks k 64 (fun j=>
     let octet r:=word_byte (vectors s (j/8)%nat r) (Z.of_nat (j mod 8)) in
     negb (Z.land (octet a) (octet b)=?0)))
 | Instr.VMOVQload d (Instr.Mem b None dd)=>Some(ScalarBytes.vector_dest s d (fun j=>
    if (j=?0)%nat then read_word (mem s) (word(regs s (g b)+Step.disp_value 1 dd)) else 0),ks)
 | Instr.VPANDNx d a b=>Some(ScalarBytes.vector_dest s d (fun j=>if (j<?2)%nat then
    word(Z.land (Z.lnot(vectors s j a)) (vectors s j b)) else 0),ks)
 | Instr.KBIN Instr.KAND d a b=>Some(s,set_mask ks d 16 (fun j=>ks a j && ks b j))
 | Instr.KBIN Instr.KXNOR d a b=>Some(s,set_mask ks d 16 (fun j=>Bool.eqb (ks a j) (ks b j)))
 | Instr.VPGATHERQQ d k i disp=>
   Some(merge s ks d k (fun j=>read_word (mem s) (word (vectors s j i+disp))),put ks k (fun _=>false))
 | Instr.VMOV false d k true (Instr.VMem (Instr.Mem b None dd))=>Some(ScalarBytes.vector_dest s d (fun j=>
    if ks k j then ScalarBytes.vector_load s j (g b) (Step.disp_value 64 dd) else 0),ks)
 | _=>None end.
Definition assemble ops := if forallb valid ops then Some(flat_map Encode.encode ops) else None.
(* The listing starts at offset [pc]; each instruction is given its end. *)
Fixpoint evaluate origin pc s ks ops:=match ops with []=>Some(s,ks) | i::rest=>
 let next:=pc+Z.of_nat(length(Encode.encode i)) in
 bind (step origin next s ks i) (fun '(t,k)=>evaluate origin next t k rest) end.
Definition execute origin ops p ks:=checked_block p (assemble ops)
 (evaluate origin (ip p-origin) (machine p) ks ops).

(* A successful step is one of the supported forms. *)
Inductive shape : Instr.instr -> Prop :=
 | is_Invert d a : shape (Instr.KNOTW d a)
 | is_Exclusive d a b : shape (Instr.KBIN Instr.KXOR d a b)
 | is_FromGpr d r : shape (Instr.KMOVWkr d r)
 | is_TestBroadcast d a t : shape (Instr.VPTESTMQ d a (Instr.VBcst (Instr.RipRel t)))
 | is_LoadRow d k b dd : shape (Instr.VMOV true d k false (Instr.VMem (Instr.Mem b None dd)))
 | is_Subtract d k a b : shape (Instr.VBIN Instr.VPSUBQ d k false a (Instr.VReg b))
 | is_BroadcastGpr d r : shape (Instr.VPBROADCASTQr d r)
 | is_WidenWords d t : shape (Instr.VPMOVZXWQ d (Instr.RipRel t))
 | is_AddQ d k a b : shape (Instr.VBIN Instr.VPADDQ d k false a (Instr.VReg b))
 | is_MaskBytes d k : shape (Instr.VPMOVM2B d k)
 | is_AbsBytes d a : shape (Instr.VPABSB d a)
 | is_WidenBytes d b dd : shape (Instr.VPMOVZXBQ d (Instr.Mem b None dd))
 | is_TestQ k a b : shape (Instr.VPTESTMQ k a (Instr.VReg b))
 | is_ZeroRow d k b dd : shape (Instr.VMOV false d k true (Instr.VMem (Instr.Mem b None dd)))
 | is_XnorWord d a b : shape (Instr.KBIN Instr.KXNOR d a b)
 | is_GatherQ d k i disp : shape (Instr.VPGATHERQQ d k i disp)
 | is_AndWord d a b : shape (Instr.KBIN Instr.KAND d a b)
 | is_LoadLowQ d b dd : shape (Instr.VMOVQload d (Instr.Mem b None dd))
 | is_AndNotXmm d a b : shape (Instr.VPANDNx d a b)
 | is_TestBytes k a b : shape (Instr.VPTESTMB k a b).
Lemma step_shape origin next s ks i r : step origin next s ks i=Some r -> shape i.
Proof.
 destruct i;try discriminate;cbn [step];
 repeat match goal with |- match ?x with _=>_ end=_ -> _=>destruct x;try discriminate end;
 constructor.
Qed.
Lemma valid_core i : valid i=true -> Instr.valid i=true.
Proof. intro V;apply andb_true_iff in V;exact (proj2 V). Qed.
Lemma step_LoadRow origin next s ks d k b off : (b<16)%nat ->
 step origin next s ks (LoadRow d k b off)=if (word(regs s b+off) mod 64=?0) then
 Some(merge s ks d k (fun j=>ScalarBytes.vector_load s j b off),ks) else None.
Proof.
 intro B;unfold LoadRow,core_mem;cbn [step].
 now rewrite Correspond.gn_gpr_nat,Basics.disp_value_for by lia.
Qed.
Lemma mapped_block origin off ops p ks bytes v k : ip p=origin+off ->
 assemble ops=Some bytes -> mapped (mem(machine p)) (ip p) bytes ->
 evaluate origin off (machine p) ks ops=Some(v,k) ->
 MemoryGeometry.fits64 (ip p) (Z.of_nat(length bytes)) ->
 execute origin ops p ks=Some(Cursor (word(ip p+Z.of_nat(length bytes))) v (carry p) (log p),k).
Proof. intros PC Enc Map Eval Fit;unfold execute;replace (ip p-origin) with off by lia;rewrite Enc;now apply checked_mapped. Qed.

Lemma stable origin ops : forall pc s ks v k, evaluate origin pc s ks ops=Some(v,k) ->
 regs v=regs s /\ mem v=mem s /\ flag v=flag s /\ (well_formed s -> well_formed v).
Proof.
 induction ops as [|op tail IH];intros pc s ks v k Exec;[injection Exec as <- <-;auto|].
 cbn [evaluate] in Exec;destruct(step origin _ s ks op) as [[u bank]|] eqn:S;[|discriminate].
 cbn [bind] in Exec;destruct(IH _ _ _ _ _ Exec) as [G [M [F W]]];rewrite G,M,F.
 destruct (step_shape _ _ _ _ _ _ S) as [d a|d a b|d r|d a target|d mask base off|d mask a b|d r|d target|d mask a b|d mask|d a|d reg disp|mask a b|d mask reg disp|d a b|d mask idx disp|d a b|d reg disp|d a b|mask a b];cbn [step] in S;try (destruct (_=?0) eqn:A;[|discriminate]);
 injection S as <- <-.
 all: split;[reflexivity|split;[reflexivity|split;[reflexivity|]]];auto.
 - intro H;apply W;destruct H as [R [Vec Bytes]];split;[exact R|split;[|exact Bytes]].
   intros j n J;unfold merge;cbn [ScalarBytes.vector_dest vectors];unfold put;destruct (d=?n)%nat;[|apply Vec,J].
   destruct (Step.selected mask (ks mask j));[apply read_word_bound,Bytes|apply Vec,J].
 - intro H;apply W;destruct H as [R [Vec Bytes]];split;[exact R|split;[|exact Bytes]].
   intros j n J;unfold merge;cbn [ScalarBytes.vector_dest vectors];unfold put;destruct (d=?n)%nat;[|apply Vec,J].
   destruct (Step.selected mask (ks mask j));[apply w64_word|apply Vec,J].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros;apply H].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J].
   epose proof(read_le_bound 2 _ (word(origin+(_+target))+2*Z.of_nat j) (proj2(proj2 H))) as B;change (256^Z.of_nat 2) with 65536 in B;cbv beta;unfold word64;split;[exact (proj1 B)|eapply Z.lt_trans;[exact (proj2 B)|lia]].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J];destruct (Step.selected mask (ks mask j));[apply w64_word|apply H,J].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros;apply read_word_bound,mask_memory].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros;apply read_word_bound,abs_memory].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J].
   pose proof(proj2(proj2 H) (word(regs s (ScalarBytes.gn reg)+Step.disp_value 8 disp)+Z.of_nat j)) as B;cbv beta;unfold word64;lia.
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J];cbv beta;destruct (ks mask j);[apply read_word_bound,H|unfold word64;lia].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J];cbv beta;destruct (Step.selected mask (ks mask j));[apply read_word_bound,H|apply H,J].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J];cbv beta;destruct (j=?0)%nat;[apply read_word_bound,H|unfold word64;lia].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J];cbv beta;destruct (j<?2)%nat;[unfold word64,word;apply Z.mod_pos_bound;lia|unfold word64;lia].
Qed.

Record unchanged entry allowed p q:Prop:=Unchanged {
 accounted_after:accounted entry allowed q; words_after:well_formed(machine q);
 registers_after:regs(machine q)=regs(machine p); memory_after:mem(machine q)=mem(machine p);
 history:log q=log p; carry_after:LinkedRun.carry q=LinkedRun.carry p
}.

Lemma mapped_slice origin text entry allowed p ks off n ops v k :
 0<=origin -> origin+Z.of_nat(length text)<=2^64 -> mapped (mem(machine p)) origin text ->
 ip p=origin+Z.of_nat off -> accounted entry allowed p -> well_formed(machine p) -> (off+n<length text)%nat ->
 assemble ops=Some(firstn n (skipn off text)) ->
 evaluate origin (Z.of_nat off) (machine p) ks ops=Some(v,k) ->
 exists q,execute origin ops p ks=Some(q,k) /\ ip q=origin+Z.of_nat(off+n) /\ machine q=v /\ unchanged entry allowed p q.
Proof.
 intros L H Map PC Acc W N Enc Eval;set (bs:=firstn n (skipn off text)) in *.
 assert (Len:length bs=n) by (unfold bs;rewrite firstn_length,skipn_length,Nat.min_l;lia).
 assert (Slice:mapped (mem(machine p)) (ip p) bs).
 { rewrite PC;apply MaskTransfer.subimage with (text:=text);[exact Map|rewrite Len;lia|now rewrite Len]. }
 destruct(stable _ _ _ _ _ _ _ Eval) as [G [M [_ V]]].
 pose proof(mapped_block _ _ _ _ _ _ _ _ PC Enc Slice Eval ltac:(rewrite PC,Len;unfold MemoryGeometry.fits64;lia)) as B.
 eexists;split;[exact B|split;[|split;[reflexivity|constructor]]].
 - cbn [ip];rewrite PC,Len,Nat2Z.inj_add,Z.add_assoc;apply word_fits;unfold word64;lia.
 - split;[exact (proj1 Acc)|];cbn [machine log];rewrite M;exact (proj2 Acc).
 - exact (V W).
 - exact G.
 - exact M.
 - reflexivity.
 - reflexivity.
Qed.

Fixpoint rows d k base off n:=match n with
 | O=>[] | S tail=>LoadRow d k base off::rows (S d) k base (off+64) tail end.

(* No masked-off lane is read. All enabled qwords come from the byte
   memory at the start of the block, even when different lanes disagree. *)
Lemma load_rows origin n : forall pc d k b off a s ks, (b<16)%nat ->
 regs s b+off=a -> a mod 64=0 -> 0<=a -> a+64*Z.of_nat n<=2^64 ->
 exists t,evaluate origin pc s ks (rows d k b off n)=Some(t,ks) /\
 regs t=regs s /\ mem t=mem s /\
 (forall i j,(i<n)%nat -> vectors t j (d+i)%nat=
  if ((k=?0)%nat || ks k j)%bool then read_word (mem s) (a+64*Z.of_nat i+8*Z.of_nat j) else vectors s j (d+i)%nat) /\
 forall r j,(r<d \/ d+n<=r)%nat -> vectors t j r=vectors s j r.
Proof.
 induction n as [|n IH];intros pc d k b off a s ks B Base Al L H.
 - exists s;repeat split;intros;reflexivity || lia.
 - set (u:=merge s ks d k (fun j=>ScalarBytes.vector_load s j b off)).
   assert (Addr:word(regs s b+off)=a) by (rewrite Base;apply word_fits;unfold word64;lia).
   assert (Op:forall next,step origin next s ks (LoadRow d k b off)=Some(u,ks)) by (intro next;rewrite step_LoadRow by exact B;now rewrite Addr,Al).
   destruct(IH (pc+Z.of_nat(length(Encode.encode(LoadRow d k b off)))) (S d) k b (off+64) (a+64) u ks B
     ltac:(change (regs s b+(off+64)=a+64);lia)
     ltac:(replace (a+64) with (a+1*64) by ring;rewrite Z.mod_add by lia;exact Al)
     ltac:(lia) ltac:(lia)) as [t [Run [G [M [Data Other]]]]].
   exists t;split;[cbn [rows evaluate];rewrite Op;exact Run|split;[exact G|split;[exact M|split]]].
   + intros [|i] j N.
     * rewrite Nat.add_0_r,Other by lia;unfold u,merge,Step.selected;cbn [ScalarBytes.vector_dest vectors];unfold put;rewrite Nat.eqb_refl.
       destruct ((k=?0)%nat || ks k j);[unfold ScalarBytes.vector_load;rewrite Addr;f_equal;ring|reflexivity].
     * replace (d+S i)%nat with (S d+i)%nat by lia;rewrite Data by lia.
       replace (a+64+64*Z.of_nat i+8*Z.of_nat j) with (a+64*Z.of_nat(S i)+8*Z.of_nat j) by lia.
       destruct ((k=?0)%nat || ks k j);[reflexivity|unfold u,merge;cbn [ScalarBytes.vector_dest vectors];unfold put;now rewrite (proj2(Nat.eqb_neq d (S d+i)) ltac:(lia))].
   + intros r j R;rewrite Other by lia;unfold u,merge;cbn [ScalarBytes.vector_dest vectors];unfold put;now rewrite (proj2(Nat.eqb_neq d r) ltac:(lia)).
Qed.
