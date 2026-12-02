(* The common symbol from its first byte through the signature-scalar call.
   It saves five registers, adds 32 to the eight signature pointers, spills
   them as the checker's pointer table at the new stack top and calls the
   checker. The checker's core contract runs under the caller's permissions
   and store policy and returns to offset 65. The symbol bytes are a
   parameter: only their decoded first block is used. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Import Basics Reads Memory Program BlockWalk BlockAccess Symbolic.
From Machine.core.theory Require Permissions Policy ByteRanges.
From Machine Require sym.assembly.Instructions sym.regions.MemoryGeometry.
From Curve25519 Require Import Scalar SignedRadix16.
From ProofArithmetic Require Import Radix.
From Ed25519Simd.SignatureScalar Require ObjectBytes OrderBytes Audit Object.
From Ed25519Simd.PrepareChunk Require Import Caller Staging Composition.
Import ListNotations. Local Open Scope Z_scope.

Definition glue rel : list instruction :=
 [(1%nat, PUSH RBX); (2%nat, PUSH R12); (2%nat, PUSH R13); (2%nat, PUSH R14); (2%nat, PUSH R15); (4%nat, ALUri Sub W64 RSP 64 Imm8);
  (3%nat, MOVrr W64 RBX RDI); (3%nat, MOVrr W64 R12 RDX); (3%nat, MOVrr W64 R13 RCX); (3%nat, MOVrr W64 R15 RSI);
  (5%nat, MOVri32 RAX 32); (6%nat, VPBROADCASTQr 0 RAX); (7%nat, VBIN VPADDQ 0 0 false 0 (VMem (Mem RSI None (Disp8 1))));
  (7%nat, VMOVstore false (Mem RSP None NoDisp) 0 0); (7%nat, LEA RDI (Mem RBX None (Disp32 512)));
  (3%nat, MOVrr W64 RSI RSP); (5%nat, CALL rel)].

Section Call.
Variables (perm:G.permissions) (pol:policy) (text:list Z) (rel wrapper slide sp dst src:Z) (c:state).
Local Notation code:=SignatureScalar.ObjectBytes.symbol_bytes.
Local Notation callee:=(slide+SignatureScalar.ObjectBytes.address).
Local Notation order:=(slide+SignatureScalar.OrderBytes.address).
(* Descriptor [j] holds a pointer; its scalar is 32 bytes further. *)
Definition pointer j := load 8 c (src+64+8*Z.of_nat j)+32.
Hypotheses
 (glue_at:decode_block 17 [(0,text)] 0=Some (glue rel))
 (call_target:wrapper+65+rel=callee)
 (text_at:loaded c wrapper text) (code_at:loaded c callee code)
 (order_at:loaded c order SignatureScalar.OrderBytes.symbol_bytes)
 (fit:0<=wrapper /\ wrapper+Z.of_nat(length text)<=2^64)
 (code_fit:0<=callee /\ callee+Z.of_nat(length code)<=2^64) (order_fit:0<=order /\ order+32<=2^64)
 (text_ro:forall j,(j<length text)%nat -> writable pol (wrapper+Z.of_nat j)=false)
 (code_ro:forall j,(j<length code)%nat -> writable pol (callee+Z.of_nat j)=false)
 (order_ro:forall j,(j<length SignatureScalar.OrderBytes.symbol_bytes)%nat -> writable pol (order+Z.of_nat j)=false)
 (text_ok:forall j,(j<length text)%nat -> G.executable perm (wrapper+Z.of_nat j)=true)
 (code_ok:forall x,callee<=x<callee+Z.of_nat(length code) -> G.executable perm x=true)
 (read_table:forall x,src+64<=x<src+128 -> G.readable perm x=true)
 (read_frame:forall x,sp-112<=x<sp-40 -> G.readable perm x=true)
 (read_order:forall x,order<=x<order+32 -> G.readable perm x=true)
 (read_scalars:forall j x,(j<8)%nat -> pointer j<=x<pointer j+32 -> G.readable perm x=true)
 (write_frame:forall x,sp-112<=x<sp -> writable pol x=true)
 (write_digits:forall x,dst+512<=x<dst+1024 -> writable pol x=true)
 (at_entry:rip c=w64(wrapper+0)) (stack:reg c RSP=sp) (output:reg c RDI=dst) (table:reg c RSI=src)
 (stack_fit:112<=sp<2^64) (src_fit:0<=src /\ src+128<=2^64) (dst_fit:0<=dst /\ dst+1024<=2^64)
 (table_apart:src+128<=sp-112 \/ sp<=src+64)
 (scalars_fit:forall j,(j<8)%nat -> pointer j+32<=2^64)
 (scalars_apart:forall j,(j<8)%nat -> (pointer j+32<=sp-112 \/ sp<=pointer j) /\
    (pointer j+32<=dst+512 \/ dst+1024<=pointer j))
 (digits_apart:(dst+1024<=sp-112 \/ sp<=dst+512) /\
    (dst+1024<=callee \/ callee+Z.of_nat(length code)<=dst+512) /\ (dst+1024<=order \/ order+32<=dst+512)).

(* At the return address: the registers the wrapper set and saved, the five
   pushed words, the result mask and the recoded rows. Other bytes keep
   their values outside the private frame and the digit rows. *)
Record returned (t:state) : Prop := Returned {
 ret_pc : rip t=w64(wrapper+65);
 ret_sp : reg t RSP=sp-104;
 ret_link : load 8 t (sp-112)=w64(wrapper+65);
 ret_pointers : forall j,(j<8)%nat -> load 8 t (sp-104+8*Z.of_nat j)=pointer j;
 ret_rows : reg t RBX=dst;
 ret_table : reg t R15=src;
 ret_r12 : reg t R12=reg c RDX;
 ret_r13 : reg t R13=reg c RCX;
 ret_r14 : reg t R14=reg c R14;
 ret_rbp : reg t RBP=reg c RBP;
 ret_pushed : load 8 t (sp-8)=reg c RBX /\ load 8 t (sp-16)=reg c R12 /\ load 8 t (sp-24)=reg c R13 /\
   load 8 t (sp-32)=reg c R14 /\ load 8 t (sp-40)=reg c R15;
 ret_bytes : forall x,~(sp-112<=x<sp) -> ~(dst+512<=x<dst+1024) -> byte t x=byte c x;
 ret_digits : recoded t (dst+512) (fun j=>load 32 c (pointer j))
}.

Theorem returns : exists k t,G.run perm pol k c=Some t /\ returned t.
Proof.
 symbolic_on text_at fit text_ro text_ok glue_at.
 intros Glue Text.
 match goal with |- exists k t,G.run perm pol k ?u=Some t /\ _ => rename u into entry end.
 (* The callee's precondition, read on the state the CALL reaches. *)
 assert (Ptr:forall j,(j<8)%nat -> SignatureScalar.Audit.ptr entry j=pointer j).
 { intros j J;unfold SignatureScalar.Audit.ptr;sym_eval.
   pose proof(load8_range c (src+64+8*Z.of_nat j));pose proof(scalars_fit j J);unfold pointer in *.
   unfold vpaddq;rewrite w64_small by lia;ring. }
 assert (Low:forall j,0<=pointer j) by (intro j;pose proof(load8_range c (src+64+8*Z.of_nat j));unfold pointer;lia).
 assert (Placed:SignatureScalar.Audit.placement entry callee (Z.of_nat(length code)) order).
 { constructor;try intros j J;try rewrite Ptr by exact J;
   unfold SignatureScalar.Audit.source,MemoryGeometry.fits64,ByteRanges.disjoint;sym_eval;
   try pose proof(scalars_fit j J);try pose proof(scalars_apart j J);try pose proof(Low j);lia. }
 assert (At:rip entry=w64 callee) by (sym_eval;f_equal;lia).
 destruct (SignatureScalar.Audit.core_return _ _ _ _ SignatureScalar.Object.assembled_signature_scalar_correct slide entry
   Placed (run_loaded _ _ _ _ _ _ _ Glue order_at order_ro) (run_loaded _ _ _ _ _ _ _ Glue code_at code_ro) At)
   as (n & t & Body & Back & Top & Saved & Rest & Mask & Digits).
 (* Its run under the caller's permissions and store policy. *)
 eapply (run_call perm pol _ _ entry (fun u=>u=t));[| | |exists n,t;split;[exact Body|reflexivity]|].
 - intros x;unfold SignatureScalar.Audit.output_policy;cbn [writable];sym_eval;intro X.
   apply andb_true_iff in X as [Lo Hi];apply Z.leb_le in Lo;apply Z.ltb_lt in Hi;apply write_digits;lia.
 - intros x X;apply Permissions.within_spec in X;apply code_ok;exact X.
 - intros x;unfold SignatureScalar.Audit.access,SignatureScalar.Audit.inputs_readable;cbn [G.readable];rewrite !orb_true_iff.
   intros [[[X|X]|X]|X].
   + revert X;sym_eval;intro X;apply Permissions.within_spec in X;apply read_frame;lia.
   + apply existsb_exists in X as (j & J & X);apply in_seq in J;rewrite Ptr in X by lia.
     apply Permissions.within_spec in X;exact (read_scalars j x ltac:(lia) X).
   + apply Permissions.within_spec in X;apply read_order;exact X.
   + revert X;sym_eval;intro X;apply Permissions.within_spec in X;apply read_frame;lia.
 - intros m u Here ->.
   (* Back in the wrapper: the return address, stack and memory. *)
   assert (Kept:forall x,~(dst+512<=x<dst+1024) -> byte t x=byte entry x).
   { intros x Out;apply Rest;unfold SignatureScalar.Audit.output;sym_eval;lia. }
   assert (Slot:forall a,sp-40<=a -> a+8<=sp -> load 8 t a=load 8 entry a).
   { intros a A B;apply load_ext;intros i I;apply Kept;destruct digits_apart as [D _];lia. }
   exists 0%nat,t;split;[reflexivity|];constructor;
     try solve [rewrite Saved by (cbn;tauto);sym_eval;reflexivity].
   + rewrite Back;sym_eval;reflexivity.
   + rewrite Top;sym_eval;lia.
   + rewrite (load_ext 8 t entry) by (intros i I;apply Kept;destruct digits_apart as [D _];lia).
     sym_eval;reflexivity.
   + intros j J;rewrite (load_ext 8 t entry) by (intros i I;apply Kept;destruct digits_apart as [D _];lia).
     rewrite <-(Ptr j J);unfold SignatureScalar.Audit.ptr;sym_eval;reflexivity.
   + repeat split;rewrite Slot by lia;sym_eval;reflexivity.
   + intros x Frame Out;rewrite Kept by exact Out;sym_eval;reflexivity.
   + split;[exact Mask|].
     intros j J;pose proof(scalars_apart j J) as Apart;pose proof(Digits j J) as D;cbv zeta in D.
     assert (Value:SignatureScalar.Audit.scalar entry j=load 32 c (pointer j)).
     { unfold SignatureScalar.Audit.scalar;rewrite Ptr by exact J;
       change (read_le 32 (byte entry) (pointer j)) with (load 32 entry (pointer j));sym_eval;reflexivity. }
     assert (Out:reg entry RDI=dst+512) by (sym_eval;reflexivity).
     rewrite Value,Out in D;exact D.
Qed.
End Call.

(* The same call for the inputs of a chunk: the core state holds the
   original bytes and the Rust arguments. *)
Definition scalar_frame p x := stack p-112<=x<stack p.
Definition digit_area p x := scratch p+digits_offset<=x<scratch p+digits_offset+512.
Definition scalar_texts common_pc text := [(common_pc,text);
 (SignatureScalar.ObjectBytes.address,SignatureScalar.ObjectBytes.symbol_bytes);
 (SignatureScalar.OrderBytes.address,SignatureScalar.OrderBytes.symbol_bytes)].
Record scalar_layout p : Prop := {
 stack_range : 112<=stack p<2^64;
 table_range : MemoryGeometry.fits64 (pointers p) 128;
 output_range : MemoryGeometry.fits64 (scratch p) 1024;
 table_apart : ByteRanges.disjoint (pointers p) 128 (stack p-112) 112;
 digits_apart : ByteRanges.disjoint (scratch p+digits_offset) 512 (stack p-112) 112;
 scalars_apart : forall j,(j<8)%nat -> MemoryGeometry.fits64 (s_ptr p j) 32 /\
   ByteRanges.disjoint (s_ptr p j) 32 (stack p-112) 112 /\
   ByteRanges.disjoint (s_ptr p j) 32 (scratch p+digits_offset) 512 }.
(* The entry state, the linked code and the permissions of the call. *)
Record scalar_setup common_pc text slide perm pol p c : Prop := {
 entry_regs : rip c=w64(slide+common_pc) /\ reg c RSP=stack p /\ reg c RDI=scratch p /\ reg c RSI=pointers p;
 entry_bytes : forall x,byte c x=original p x;
 entry_texts : forall a bs,In (a,bs) (scalar_texts common_pc text) ->
   loaded c (slide+a) bs /\ MemoryGeometry.fits64 (slide+a) (Z.of_nat(length bs)) /\
   forall x,slide+a<=x<slide+a+Z.of_nat(length bs) -> writable pol x=false;
 entry_fetch : forall a bs,In (a,bs) [(common_pc,text);
   (SignatureScalar.ObjectBytes.address,SignatureScalar.ObjectBytes.symbol_bytes)] ->
   forall x,slide+a<=x<slide+a+Z.of_nat(length bs) -> G.executable perm x=true;
 entry_reads : forall x,pointers p+signature_row<=x<pointers p+128 \/ stack p-112<=x<stack p-40 \/
   slide+SignatureScalar.OrderBytes.address<=x<slide+SignatureScalar.OrderBytes.address+32 \/
   (exists j,(j<8)%nat /\ s_ptr p j<=x<s_ptr p j+32) -> G.readable perm x=true;
 entry_writes : forall x,scalar_frame p x \/ digit_area p x -> writable pol x=true }.

Local Lemma apart pol a n b m : 0<n -> 0<m ->
 (forall x,a<=x<a+n -> writable pol x=true) -> (forall x,b<=x<b+m -> writable pol x=false) -> a+n<=b \/ b+m<=a.
Proof.
 intros N M W R;destruct (Z.le_gt_cases (a+n) b);[now left|];destruct (Z.le_gt_cases (b+m) a);[now right|].
 exfalso;pose proof (W (Z.max a b) ltac:(lia));pose proof (R (Z.max a b) ltac:(lia));congruence.
Qed.

Section Chunk.
Variables (common_pc:Z) (text:list Z) (slide:Z) (perm:G.permissions) (pol:policy) (p:inputs) (c:state).
Hypotheses (glue_at:decode_block 17 [(0,text)] 0=Some (glue (scalar_rel common_pc)))
 (layout:scalar_layout p) (setup:scalar_setup common_pc text slide perm pol p c).
Lemma pointer_source j : pointer (pointers p) c j=s_ptr p j.
Proof.
 destruct setup as [_ same _ _ _ _].
 unfold pointer,s_ptr,lane_ptr,source,signature_row,scalar_offset;f_equal;cbn [Bool.eqb].
 unfold ByteRanges.read_word;change (load 8 c (pointers p+64+8*Z.of_nat j)=read_le 8 (original p) (pointers p+64+8*Z.of_nat j)).
 apply read_le_ext;intros;apply same.
Qed.
Lemma scalar_source j : load 32 c (s_ptr p j)=signature_scalar p j.
Proof.
 destruct setup as [_ same _ _ _ _].
 unfold signature_scalar;change (read_le 32 (byte c) (s_ptr p j)=read_le 32 (original p) (s_ptr p j));apply read_le_ext;intros;apply same.
Qed.

Theorem called : exists k t,G.run perm pol k c=Some t /\
 rip t=w64(slide+common_pc+65) /\ reg t RSP=workspace p /\
 load 8 t (workspace p-8)=w64(slide+common_pc+65) /\
 (forall j,(j<8)%nat -> load 8 t (workspace p+8*Z.of_nat j)=s_ptr p j) /\
 (forall x,~scalar_frame p x -> ~digit_area p x -> byte t x=original p x) /\
 scalar_result p t.
Proof.
 pose proof pointer_source as Ptr;pose proof scalar_source as Value.
 destruct setup as [[PC [SP [DI SI]]] Same Texts Fetch Reads Writes].
 destruct layout as [Stack Table Digits TableApart DigitsApart Scalars].
 unfold scalar_texts in Texts.
 destruct (Texts _ _ ltac:(left;reflexivity)) as [TextAt [TextFit TextRO]].
 destruct (Texts _ _ ltac:(right;left;reflexivity)) as [CodeAt [CodeFit CodeRO]].
 destruct (Texts _ _ ltac:(right;right;left;reflexivity)) as [OrderAt [OrderFit OrderRO]].
 pose proof (Fetch _ _ ltac:(left;reflexivity)) as TextX.
 pose proof (Fetch _ _ ltac:(right;left;reflexivity)) as CodeX.
 unfold MemoryGeometry.fits64,ByteRanges.disjoint,scalar_frame,digit_area,workspace,frame,allocation,digits_offset,signature_row in *.
 cbn [length saves] in *.
 edestruct (returns perm pol text (scalar_rel common_pc) (slide+common_pc) slide (stack p) (scratch p) (pointers p) c)
   as (k & t & Run & [Back Top Ret Spill _ _ _ _ _ _ _ Mem [Mask Out]]).
 all:cycle 1.
 all:try assumption.
 all:try (intros;apply Reads;lia).
 all:try (intros;apply Writes;lia).
 all:try (intros;first [apply TextRO;lia|apply CodeRO;lia|apply OrderRO;lia|apply TextX;lia|apply CodeX;lia]).
 all:try (intros;rewrite ?Ptr in *;pose proof (Scalars _ H);lia).
 all:try (rewrite ?Ptr in *;lia).
 - apply scalar_target.
 - intros j x J X;rewrite Ptr in X;apply Reads;right;right;right;exists j;split;assumption.
 - rewrite Z.add_0_r;exact PC.
 - assert (Code:0<Z.of_nat(length SignatureScalar.ObjectBytes.symbol_bytes)) by (vm_compute;reflexivity).
   assert (Order:Z.of_nat(length SignatureScalar.OrderBytes.symbol_bytes)=32) by (vm_compute;reflexivity).
   rewrite Order in OrderRO.
   assert (A:forall b m,0<m -> (forall x,b<=x<b+m -> writable pol x=false) -> scratch p+1024<=b \/ b+m<=scratch p+512).
   { intros b m M R;replace (scratch p+1024) with (scratch p+512+512) by ring.
     apply (apart pol);try lia;[intros;apply Writes;lia|exact R]. }
   split;[lia|split;apply A;try lia;assumption].
 - change (8*Z.of_nat 5+64) with 104 in *.
   exists k,t;split;[exact Run|].
   split;[rewrite Back;f_equal;ring|].
   split;[exact Top|].
   split;[replace (stack p-104-8) with (stack p-112) by ring;rewrite Ret;f_equal;ring|].
   split;[intros j J;rewrite Spill,Ptr by exact J;reflexivity|].
   split;[intros x F D;rewrite Mem by lia;apply Same|].
   split;[exact Mask|].
   intros j J;specialize (Out j J);rewrite Ptr,Value in Out;exact Out.
Qed.
End Chunk.
