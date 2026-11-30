From Machine.core Require Bits.
From Machine.core Require Step.
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.assembly.ProgramLayout sym.assembly.VectorMoves sym.regions.WordBounds
 sym.cursors.WordSemantics sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.cursors.MappedFetch sym.regions.ByteMemory sym.regions.FlatMemory.
From Machine Require sym.cursors.ScalarBytes sym.cursors.ScalarWords sym.masks.MaskTransfer sym.masks.MaskedWords.
From Machine.core Require State Instr Encode.
Import ListNotations. Local Open Scope Z_scope.

(* Straight-line, store-free instructions on the architectural predicate bank.
   A masked vector destination merges inactive lanes with its old value. *)
Inductive op :=
 | Invert (d a:nat) | Exclusive (d a b:nat) | FromGpr (d r:nat)
 | TestBroadcast (d a:nat) (target:Z)
 | LoadRow (d k base:nat) (offset:Z) | Subtract (d k a b:nat)
 | BroadcastGpr (d r:nat) | WidenWords (d:nat) (target:Z)
 | AddQ (d k a b:nat) | MaskBytes (d k:nat) | AbsBytes (d a:nat)
 | WidenBytes (d base:nat) (disp:Z) | TestQ (k a b:nat) | ZeroRow (d k base:nat) (disp:Z)
 | XnorWord (d a b:nat) | GatherQ (d k index:nat) (disp:Z)
 | AndWord (d a b:nat) | LoadLowQ (d base:nat) (disp:Z) | AndNotXmm (d a b:nat)
 | TestBytes (k a b:nat).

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

(* Each operation is one core instruction; its bytes are the core encoder's.
   A RIP-relative operand is a displacement from the end of the instruction. *)
Definition rip_instr pc target (mk:Z->Instr.instr) :=
 mk (target-(pc+Z.of_nat(length(Encode.encode(mk 0))))).
Definition test_rip d a disp := Instr.VPTESTMQ d a (Instr.VBcst (Instr.RipRel disp)).
Definition widen_rip d disp := Instr.VPMOVZXWQ d (Instr.RipRel disp).
Definition core_at pc op:=let g:=ProgramLayout.gpr_nat in let mem:=VectorMoves.core_mem in match op with
 | Invert d a=>Instr.KNOTW d a | Exclusive d a b=>Instr.KBIN Instr.KXOR d a b
 | FromGpr d r=>Instr.KMOVWkr d (g r)
 | TestBroadcast d a t=>rip_instr pc t (test_rip d a)
 | LoadRow d k b off=>Instr.VMOV true d k false (Instr.VMem (mem 64 b off))
 | Subtract d k a b=>Instr.VBIN Instr.VPSUBQ d k false a (Instr.VReg b)
 | BroadcastGpr d r=>Instr.VPBROADCASTQr d (g r)
 | WidenWords d t=>rip_instr pc t (widen_rip d)
 | AddQ d k a b=>Instr.VBIN Instr.VPADDQ d k false a (Instr.VReg b)
 | MaskBytes d k=>Instr.VPMOVM2B d k | AbsBytes d a=>Instr.VPABSB d a
 | WidenBytes d b disp=>Instr.VPMOVZXBQ d (mem 8 b disp)
 | TestQ k a b=>Instr.VPTESTMQ k a (Instr.VReg b) | TestBytes k a b=>Instr.VPTESTMB k a b
 | XnorWord d a b=>Instr.KBIN Instr.KXNOR d a b | AndWord d a b=>Instr.KBIN Instr.KAND d a b
 | LoadLowQ d b disp=>Instr.VMOVQload d (mem 1 b disp)
 | AndNotXmm d a b=>Instr.VPANDNx d a b
 | GatherQ d k i disp=>Instr.VPGATHERQQ d k i disp
 | ZeroRow d k b disp=>Instr.VMOV false d k true (Instr.VMem (mem 64 b disp))
 end.
Definition encode pc op:=Encode.encode (core_at pc op).
Definition valid pc op:=let kr k:=(k<?8)%nat in let vr r:=(r<?32)%nat in match op with
 | Invert d a=>kr d && kr a | Exclusive d a b=>kr d && kr a && kr b
 | FromGpr d r=>kr d && (r<?16)%nat
 | TestBroadcast d a t=>kr d && vr a && signed 32 (MaskedWords.relative pc t (fun x=>Encode.encode (test_rip d a x)))
 | LoadRow d k b off=>vr d && kr k && (b<?16)%nat && signed 32 off
 | Subtract d k a b | AddQ d k a b=>vr d && kr k && vr a && vr b
 | BroadcastGpr d r=>vr d && (r<?16)%nat
 | WidenWords d t=>vr d && signed 32 (MaskedWords.relative pc t (fun x=>Encode.encode (widen_rip d x)))
 | MaskBytes d k=>vr d && kr k | AbsBytes d a=>vr d && vr a
 | WidenBytes d b disp=>vr d && (b<?16)%nat && signed 32 disp
 | TestQ k a b | TestBytes k a b=>kr k && vr a && vr b
 | LoadLowQ d b disp=>(d<?16)%nat && (b<?8)%nat && signed 32 disp
 | AndNotXmm d a b=>(d<?16)%nat && (a<?16)%nat && (b<?8)%nat
 | AndWord d a b | XnorWord d a b=>kr d && kr a && kr b
 | GatherQ d k i disp=>vr d && vr i && negb (Nat.eqb d i) && (0<?k)%nat && kr k && signed 32 disp
 | ZeroRow d k b disp=>vr d && (0<?k)%nat && kr k && (b<?16)%nat && signed 32 disp end.

Definition set_mask (ks:MaskTransfer.bank) d n f:=put ks d (fun j=>(j<?n)%nat && f j).
Definition merge s (ks:MaskTransfer.bank) d k f:=ScalarBytes.vector_dest s d (fun j=>
 if ((k=?0)%nat || ks k j)%bool then f j else vectors s j d).
Definition step origin s (ks:MaskTransfer.bank) op : option (cpu*MaskTransfer.bank) :=match op with
 | Invert d a=>Some(s,set_mask ks d 16 (fun j=>negb(ks a j)))
 | Exclusive d a b=>Some(s,set_mask ks d 16 (fun j=>xorb (ks a j) (ks b j)))
 | FromGpr d r=>Some(s,set_mask ks d 16 (fun j=>Z.testbit (regs s r) (Z.of_nat j)))
 | TestBroadcast d a t=>let rhs:=read_word (mem s) (word(origin+t)) in
    Some(s,set_mask ks d 8 (fun j=>negb (Z.land (vectors s j a) rhs=?0)))
 | LoadRow d k b off=>if (word(regs s b+off) mod 64=?0) then
    Some(merge s ks d k (fun j=>ScalarBytes.vector_load s j b off),ks) else None
 | Subtract d k a b=>Some(merge s ks d k (fun j=>Bits.vpsubq (vectors s j a) (vectors s j b)),ks)
 | BroadcastGpr d r=>Some(ScalarBytes.vector_dest s d (fun _=>regs s r),ks)
 | WidenWords d t=>Some(ScalarBytes.vector_dest s d (fun j=>read_le 2 (mem s) (word(origin+t)+2*Z.of_nat j)),ks)
 | AddQ d k a b=>Some(merge s ks d k (fun j=>Bits.vpaddq (vectors s j a) (vectors s j b)),ks)
 | MaskBytes d k=>Some(ScalarBytes.vector_dest s d (mask_qword (ks k)),ks)
 | AbsBytes d a=>Some(ScalarBytes.vector_dest s d (fun j=>abs_qword (vectors s j a)),ks)
 | WidenBytes d b disp=>Some(ScalarBytes.vector_dest s d (fun j=>mem s (word(regs s b+disp)+Z.of_nat j)),ks)
 | TestQ k a b=>Some(s,set_mask ks k 8 (fun j=>negb (Z.land (vectors s j a) (vectors s j b)=?0)))
 | TestBytes k a b=>Some(s,set_mask ks k 64 (fun j=>
     let octet r:=word_byte (vectors s (j/8)%nat r) (Z.of_nat (j mod 8)) in
     negb (Z.land (octet a) (octet b)=?0)))
 | LoadLowQ d b disp=>Some(ScalarBytes.vector_dest s d (fun j=>if (j=?0)%nat then read_word (mem s) (word(regs s b+disp)) else 0),ks)
 | AndNotXmm d a b=>Some(ScalarBytes.vector_dest s d (fun j=>if (j<?2)%nat then
    word(Z.land (Z.lnot(vectors s j a)) (vectors s j b)) else 0),ks)
 | AndWord d a b=>Some(s,set_mask ks d 16 (fun j=>ks a j && ks b j))
 | XnorWord d a b=>Some(s,set_mask ks d 16 (fun j=>Bool.eqb (ks a j) (ks b j)))
 | GatherQ d k i disp=>
   Some(merge s ks d k (fun j=>read_word (mem s) (word (vectors s j i+disp))),put ks k (fun _=>false))
 | ZeroRow d k b disp=>Some(ScalarBytes.vector_dest s d (fun j=>if ks k j then ScalarBytes.vector_load s j b disp else 0),ks)
 end.
Definition assemble := Encode.assemble_at valid encode.
Fixpoint evaluate origin s ks ops:=match ops with []=>Some(s,ks) | op::rest=>
 bind (step origin s ks op) (fun '(t,k)=>evaluate origin t k rest) end.
Definition execute origin ops p ks:=checked_block p (assemble (ip p-origin) ops)
 (evaluate origin (machine p) ks ops).

Lemma mapped_block origin off ops p ks bytes v k : ip p=origin+off ->
 assemble off ops=Some bytes -> mapped (mem(machine p)) (ip p) bytes ->
 evaluate origin (machine p) ks ops=Some(v,k) ->
 MemoryGeometry.fits64 (ip p) (Z.of_nat(length bytes)) ->
 execute origin ops p ks=Some(Cursor (word(ip p+Z.of_nat(length bytes))) v (carry p) (log p),k).
Proof. intros PC Enc Map Eval Fit;unfold execute;replace (ip p-origin) with off by lia;rewrite Enc;now apply checked_mapped. Qed.

Lemma stable origin ops : forall s ks v k, evaluate origin s ks ops=Some(v,k) ->
 regs v=regs s /\ mem v=mem s /\ flag v=flag s /\ (well_formed s -> well_formed v).
Proof.
 induction ops as [|op tail IH];intros s ks v k Exec;[injection Exec as <- <-;auto|].
 cbn [evaluate] in Exec;destruct(step origin s ks op) as [[u bank]|] eqn:S;[|discriminate].
 cbn [bind] in Exec;destruct(IH _ _ _ _ Exec) as [G [M [F W]]];rewrite G,M,F.
 destruct op as [d a|d a b|d r|d a target|d mask base off|d mask a b|d r|d target|d mask a b|d mask|d a|d reg disp|mask a b|d mask reg disp|d a b|d mask idx disp|d a b|d reg disp|d a b|mask a b];cbn [step] in S;try (destruct (_=?0) eqn:A;[|discriminate]);
 injection S as <- <-.
 all: split;[reflexivity|split;[reflexivity|split;[reflexivity|]]];auto.
 - intro H;apply W;destruct H as [R [Vec Bytes]];split;[exact R|split;[|exact Bytes]].
   intros j n J;unfold merge;cbn [ScalarBytes.vector_dest vectors];unfold put;destruct (d=?n)%nat;[|apply Vec,J].
   destruct ((mask=?0)%nat || ks mask j);[apply read_word_bound,Bytes|apply Vec,J].
 - intro H;apply W;destruct H as [R [Vec Bytes]];split;[exact R|split;[|exact Bytes]].
   intros j n J;unfold merge;cbn [ScalarBytes.vector_dest vectors];unfold put;destruct (d=?n)%nat;[|apply Vec,J].
   destruct ((mask=?0)%nat || ks mask j);[apply low64_word|apply Vec,J].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros;apply H].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J].
   pose proof(read_le_bound 2 _ (word(origin+target)+2*Z.of_nat j) (proj2(proj2 H))) as B;change (256^Z.of_nat 2) with 65536 in B;cbv beta;unfold word64;split;[exact (proj1 B)|eapply Z.lt_trans;[exact (proj2 B)|lia]].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J];destruct ((mask=?0)%nat || ks mask j);[apply low64_word|apply H,J].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros;apply read_word_bound,mask_memory].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros;apply read_word_bound,abs_memory].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J].
   pose proof(proj2(proj2 H) (word(regs s reg+disp)+Z.of_nat j)) as B;cbv beta;unfold word64;lia.
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J];cbv beta;destruct (ks mask j);[apply read_word_bound,H|unfold word64;lia].
 - intro H;apply W,ScalarWords.set_vector_words;[exact H|intros j J];cbv beta;destruct ((mask=?0)%nat || ks mask j);[apply read_word_bound,H|apply H,J].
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
 assemble (Z.of_nat off) ops=Some(firstn n (skipn off text)) ->
 evaluate origin (machine p) ks ops=Some(v,k) ->
 exists q,execute origin ops p ks=Some(q,k) /\ ip q=origin+Z.of_nat(off+n) /\ machine q=v /\ unchanged entry allowed p q.
Proof.
 intros L H Map PC Acc W N Enc Eval;set (bs:=firstn n (skipn off text)) in *.
 assert (Len:length bs=n) by (unfold bs;rewrite firstn_length,skipn_length,Nat.min_l;lia).
 assert (Slice:mapped (mem(machine p)) (ip p) bs).
 { rewrite PC;apply MaskTransfer.subimage with (text:=text);[exact Map|rewrite Len;lia|now rewrite Len]. }
 destruct(stable _ _ _ _ _ _ Eval) as [G [M [_ V]]].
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
Lemma load_rows origin n : forall d k b off a s ks,
 regs s b+off=a -> a mod 64=0 -> 0<=a -> a+64*Z.of_nat n<=2^64 ->
 exists t,evaluate origin s ks (rows d k b off n)=Some(t,ks) /\
 regs t=regs s /\ mem t=mem s /\
 (forall i j,(i<n)%nat -> vectors t j (d+i)%nat=
  if ((k=?0)%nat || ks k j)%bool then read_word (mem s) (a+64*Z.of_nat i+8*Z.of_nat j) else vectors s j (d+i)%nat) /\
 forall r j,(r<d \/ d+n<=r)%nat -> vectors t j r=vectors s j r.
Proof.
 induction n as [|n IH];intros d k b off a s ks Base Al L H.
 - exists s;repeat split;intros;reflexivity || lia.
 - set (u:=merge s ks d k (fun j=>ScalarBytes.vector_load s j b off)).
   assert (Addr:word(regs s b+off)=a) by (rewrite Base;apply word_fits;unfold word64;lia).
   assert (Op:step origin s ks (LoadRow d k b off)=Some(u,ks)) by (cbn [step];now rewrite Addr,Al).
   destruct(IH (S d) k b (off+64) (a+64) u ks
     ltac:(change (regs s b+(off+64)=a+64);lia)
     ltac:(replace (a+64) with (a+1*64) by ring;rewrite Z.mod_add by lia;exact Al)
     ltac:(lia) ltac:(lia)) as [t [Run [G [M [Data Other]]]]].
   exists t;split;[cbn [rows evaluate];rewrite Op;exact Run|split;[exact G|split;[exact M|split]]].
   + intros [|i] j N.
     * rewrite Nat.add_0_r,Other by lia;unfold u,merge;cbn [ScalarBytes.vector_dest vectors];unfold put;rewrite Nat.eqb_refl.
       destruct ((k=?0)%nat || ks k j);[unfold ScalarBytes.vector_load;rewrite Addr;f_equal;ring|reflexivity].
     * replace (d+S i)%nat with (S d+i)%nat by lia;rewrite Data by lia.
       replace (a+64+64*Z.of_nat i+8*Z.of_nat j) with (a+64*Z.of_nat(S i)+8*Z.of_nat j) by lia.
       destruct ((k=?0)%nat || ks k j);[reflexivity|unfold u,merge;cbn [ScalarBytes.vector_dest vectors];unfold put;now rewrite (proj2(Nat.eqb_neq d (S d+i)) ltac:(lia))].
   + intros r j R;rewrite Other by lia;unfold u,merge;cbn [ScalarBytes.vector_dest vectors];unfold put;now rewrite (proj2(Nat.eqb_neq d r) ltac:(lia)).
Qed.
