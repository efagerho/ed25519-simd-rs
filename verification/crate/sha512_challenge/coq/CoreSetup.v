(* The quantitative SHA length fields come from the loaded input array.
   Save the 128-bit length and last-block number at their actual stack slots. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Access BlockWalk.
From Machine.core.theory Require FrameEnter VectorSpill Policy.
From Machine.core.theory Require Alignment.
From Ed25519Simd.Sha512Challenge Require CoreEntry CoreLengths Frame Output.
From Machine Require sym.cursors.StateView sym.cursors.Related.
From SHA512 Require Spec LengthTrailer.

Local Open Scope Z_scope.
Definition bp s:=reg s RSP-8.
Definition stack s:=bp s-bp s mod 64-704.
Definition ready s t:=
 reg t RBP=bp s /\ reg t RSP=stack s /\ reg t R9=reg s RCX /\ reg t R11=reg s R8 /\
 (forall g,g<>RBP -> g<>RSP -> g<>R9 -> g<>R11 -> reg t g=reg s g) /\
 kmasks t=kmasks s /\ (forall r j,(r<24 \/ 26<r)%nat -> lane t r j=lane s r j) /\
 (forall row j,(row<3)%nat -> (j<8)%nat ->
   load 8 t (stack s+512+64*Z.of_nat row+8*Z.of_nat j)=
   Frame.length_word (vload s (reg s R8) j) row) /\
 load 8 t (bp s)=reg s RBP /\
 forall x,(x<bp s \/ bp s+8<=x) -> (x<stack s+512 \/ stack s+704<=x) -> byte t x=byte s x.

Definition saved_word s t row j:=load 8 t (stack s+512+64*Z.of_nat row+8*Z.of_nat j).
Definition trailers s t:=forall j,(j<8)%nat ->
 let msg:=Output.challenge_input (StateView.cpu s) j in
 saved_word s t 2 j=Z.of_nat(Loader.last_block msg) /\
 (Spec.big_endian 8 (Z.to_N (saved_word s t 0 j)) ++ Spec.big_endian 8 (Z.to_N (saved_word s t 1 j)))%list=
 Spec.big_endian 16 (Spec.bit_length msg).
Theorem trailer s t : (forall row j,(row<3)%nat -> (j<8)%nat ->
 saved_word s t row j=Frame.length_word (vload s (reg s R8) j) row) -> Frame.bounded_lengths (StateView.cpu s) -> trailers s t.
Proof.
 intros Rows Bounds j J msg.
 pose proof (Frame.length_words _ _ Bounds J) as [_ [Last Trailer]].
 assert (Len:vload s (reg s R8) j=Output.message_length (StateView.cpu s) j).
 { unfold vload;apply (Related.rd_word _ _ _ _ (StateView.words s) (StateView.represents s)). }
 rewrite !Rows by lia;rewrite Len;fold (Frame.length_value (StateView.cpu s) 2 j)
   (Frame.length_value (StateView.cpu s) 0 j) (Frame.length_value (StateView.cpu s) 1 j).
 split;[exact Last|rewrite Trailer;apply LengthTrailer.trailer_correct].
Qed.

Definition spill_code:=VectorSpill.code RSP 512 24 0 3.
Definition literals (rom:list Z):=(80<=length rom)%nat /\ le_value(firstn 8 (skipn 64 rom))=64 /\
 le_value(firstn 8 (skipn 72 rom))=80.
Definition reads s table x:=within (reg s R8) 64 x || within (table+64) 16 x.
Definition native pc code ro rom:=forall slide pol s,let a:=slide+pc in let table:=slide+ro in
 loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 ->
 loaded s table rom -> 0<=table -> table+Z.of_nat(length rom)<=2^64 ->
 (forall x,a<=x<a+Z.of_nat(length code) \/ table<=x<table+Z.of_nat(length rom) -> writable pol x=false) ->
 0<=stack s -> (forall x,stack s<=x<reg s RSP -> writable pol x=true) ->
 reg s R8+64<=2^64 -> (reg s R8+64<=bp s \/ bp s+8<=reg s R8) ->
 rip s=w64 a -> exists t,CoreEntry.Guard.run (CoreEntry.Guard.Permissions (within a (Z.of_nat(length code))) (reads s table)) pol 15 s=Some t /\ rip t=w64(a+92) /\ ready s t.

Theorem checked pc code ro rom : CoreEntry.linked code -> CoreLengths.linked pc code ro ->
 encoded_at code 68 spill_code -> literals rom -> native pc code ro rom.
Proof.
 intros Pro Lens Spill [Size [A B]] slide pol s a table Map Lo Hi ROM TL TH Readonly Room Allow LEnd Apart IP.
 pose proof (w64_range (gprs s RSP)) as SP;change (0<=reg s RSP<2^64) in SP.
 pose proof (Z.mod_pos_bound (bp s) 64 ltac:(lia)) as Mod.
 assert (BP:FrameEnter.slot s=bp s) by (unfold FrameEnter.slot;apply w64_small;unfold stack,bp in *;lia).
 assert (Aligned:FrameEnter.aligned s=bp s-bp s mod 64).
 { unfold FrameEnter.aligned;rewrite BP,Alignment.and_rsp_64;apply w64_small;unfold stack,bp in *;lia. }
 assert (Stack:w64(FrameEnter.aligned s-704)=stack s).
 { rewrite Aligned;apply w64_small;unfold stack,bp in *;lia. }
 assert (Push:State.permitted pol (FrameEnter.slot s) 8=true).
 { apply forallb_forall;intros i I;apply in_seq in I;rewrite BP;apply Allow;unfold stack,bp in *;lia. }
 assert (Text:forall x,a<=x<a+Z.of_nat(length code) -> writable pol x=false) by (intros;apply Readonly;auto).
 destruct (CoreEntry.setup code Pro a pol s Map Lo Hi Text IP Push) as (f & Enter & At & F).
 pose proof (run_erases _ _ _ _ _ Enter) as Six.
 destruct F as [Base [Top [Ptrs [LensPtr [Rest [Saved [Vectors Masks]]]]]]].
 rewrite BP in Base,Saved;rewrite Stack in Top.
 assert (Cf:loaded f a code) by (intros i I;unfold byte;rewrite (Policy.run_confined _ _ _ _ Six _
   (Text (a+Z.of_nat i) ltac:(lia)));apply Map,I).
 assert (Rf:loaded f table rom) by (intros i I;unfold byte;rewrite (Policy.run_confined _ _ _ _ Six _
   (Readonly (table+Z.of_nat i) ltac:(right;lia)));apply ROM,I).
 destruct (CoreLengths.checked pc code ro Lens slide f Cf Lo Hi TL ltac:(lia) ltac:(rewrite LensPtr;exact LEnd) At
   ltac:(exact (eq_trans (load_loaded 8 f table 64 rom Rf ltac:(lia)) A))
   ltac:(exact (eq_trans (load_loaded 8 f table 72 rom Rf ltac:(lia)) B)))
   as (v & Calc & PC & G & M & K & Kept & Values).

 assert (Cv:loaded v a code) by (intros i I;unfold byte;rewrite M;apply Cf,I).
 assert (Vtop:reg v RSP=stack s) by (unfold reg;rewrite G;exact Top).
 assert (Addr:forall i,VectorSpill.address RSP 512 v i=stack s+512+64*Z.of_nat i).
 { intro;unfold VectorSpill.address,VectorSpill.disp;rewrite Vtop;ring. }
 assert (Align:(stack s+512) mod 64=0).
 { unfold stack;replace (bp s-bp s mod 64-704+512) with ((bp s/64-3)*64) by
     (pose proof (Z.div_mod (bp s) 64 ltac:(lia));lia);apply Z.mod_mul;lia. }
 destruct (VectorSpill.run_rows RSP 512 24 code a 68 3 pol v Spill Cv Lo Hi Text
   ltac:(rewrite Addr;now rewrite Z.mul_0_r,Z.add_0_r) ltac:(rewrite Addr;lia) ltac:(rewrite Addr;unfold stack,bp in *;lia)
   ltac:(intros x X;rewrite Addr in X;apply Allow;unfold stack,bp in *;lia) PC) as (t & Store & End & Same & Bytes).
 exists t;split.
 - eapply (run_append _ pol 6 9).
   + eapply (run_weaken_reads _ (fun _=>false));[intros x H;discriminate H|exact Enter].
   + eapply (run_append _ pol 6 3).
     * eapply (run_weaken (CoreEntry.Guard.Permissions (within a (Z.of_nat(length code))) (CoreLengths.reads f table)) _ CoreLengths.no_stores pol);[intros x Bad;discriminate Bad| | |exact Calc].
       -- intros x H;exact H.
       -- intros x;unfold CoreLengths.reads;rewrite LensPtr;trivial.
     * eapply (run_weaken_reads _ (fun _=>false));[intros x H;discriminate H|exact Store].
 - split;[change (rip t=w64(a+92));rewrite End;change (w64(a+68+24)=w64(a+92));f_equal;ring|].
   destruct Same as [Gt [Vt [Kt _]]]. assert (Regs:forall g,reg t g=reg f g) by (intros;unfold reg;now rewrite Gt,G).
   unfold ready;rewrite !Regs,Base,Top,Ptrs,LensPtr;do 4 (split;[reflexivity|]).
   split;[intros;rewrite Regs;apply Rest;assumption|]. rewrite Kt,K,Masks;split;[reflexivity|split].
   + intros r j J;change (w64(vecs t r j)=lane s r j);rewrite Vt;change (lane v r j=lane s r j).
     rewrite Kept by exact J;unfold lane;now rewrite Vectors.
   + assert (Outside:forall x,(x<stack s+512 \/ stack s+704<=x) -> byte t x=byte f x).
     { intros x X;unfold byte;rewrite Bytes,VectorSpill.written_out,M;[reflexivity|rewrite Addr;lia]. }
     assert (Unpushed:forall x,(x<bp s \/ bp s+8<=x) -> byte f x=byte s x).
     { intros x X;unfold byte;rewrite Saved;unfold write_mem;destruct (Z.leb_spec0 (bp s) x),(Z.ltb_spec0 x (bp s+8));cbn;try lia;reflexivity. }
     split.
     * intros row j R J;rewrite <-Addr,(VectorSpill.read_row RSP 512 24 v t 3 0 (mem v) row j Bytes ltac:(lia) J),Values by exact R.
       f_equal;unfold CoreLengths.length_at,vload;rewrite LensPtr;apply load_ext;intros i I.
       apply Unpushed;change (i<8)%nat in I;lia.
     * split;[|intros x X Y;rewrite Outside,Unpushed;auto].
       assert (One:State.store State.open s (bp s) 8 (byte_of(reg s RBP))=
         Some(with_mem s (write_mem (mem s) (bp s) 8 (byte_of(reg s RBP))))) by reflexivity.
       pose proof (load_store8 _ _ _ _ _ One) as Load.
       rewrite w64_small in Load by apply w64_range;rewrite <-Load.
       apply load_ext;intros i I;rewrite Outside by (right;unfold stack;lia).
       unfold byte;rewrite Saved;reflexivity.
Qed.
