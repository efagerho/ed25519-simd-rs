(* The eight IV broadcasts and the eight R || A prefix loads. Every row
   uses the same checked instruction proof with its own register and offset. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Memory Program Permissions BlockWalk.
From Machine.core.theory Require Policy.
From Ed25519Simd.Sha512Challenge Require VectorRows.
From Ed25519Simd.Sha512Challenge Require Image Block CoreSetup Frame.
From Machine.sym.assembly Require VectorMoves.
From SHA512 Require Spec.
Import ListNotations. Local Open Scope Z_scope.
Module Guard:=Machine.core.Access.
Definition readonly:=Policy (fun _=>false).
Definition iv_site i:=(92+10*i)%nat.
Definition iv pc ro i:=VPBROADCASTQm (16+i)%nat
 (RipRel (ro+128+8*Z.of_nat i-(pc+Z.of_nat(iv_site(S i))))).
Definition iv_word i:=Z.of_N (nth i (Block.spill Spec.initial) 0%N).
Definition iv_link pc code ro rom:= (192<=length rom)%nat /\ forall i,(i<8)%nat ->
 encoded_at code (iv_site i) [iv pc ro i] /\
 (iv_site i+length(encode(iv pc ro i))=iv_site(S i))%nat /\
 le_value (firstn 8 (skipn (128+8*i) rom))=iv_word i.

Theorem iv_rows pc code ro rom slide s : iv_link pc code ro rom ->
 let a:=slide+pc in let table:=slide+ro in loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 ->
 loaded s table rom -> 0<=table -> table+Z.of_nat(length rom)<=2^64 -> rip s=w64(a+92) ->
 exists t,Guard.run (Guard.Permissions (within a (Z.of_nat(length code))) (within (table+128) 64)) readonly 8 s=Some t /\
 rip t=w64(a+172) /\ VectorRows.stored 16 (fun i _=>iv_word i) s t 8.
Proof.
 intros [Size Link] a table Map Lo Hi ROM TL TH At.
 refine (VectorRows.load_rows _ _ 16 8 1 (fun i=>a+Z.of_nat(iv_site i)) (fun i _=>iv_word i) s _ 8 ltac:(lia) At).
 intros i I u [G [M Same]] PC;destruct (Link i I) as [[Room [Bytes Valid]] [Width Value]].
 set (addr:=table+128+8*Z.of_nat i). set (next:=a+Z.of_nat(iv_site(S i))).
 assert (Addr:w64(next+(ro+128+8*Z.of_nat i-(pc+Z.of_nat(iv_site(S i)))))=addr).
 { unfold next,addr,a,table;replace (slide+pc+Z.of_nat(iv_site(S i))+
     (ro+128+8*Z.of_nat i-(pc+Z.of_nat(iv_site(S i))))) with (slide+ro+128+8*Z.of_nat i) by ring;
   apply w64_small;unfold table in *;lia. }
 assert (Word:load 8 u addr=iv_word i).
 { rewrite (load_ext _ _ _ _ (fun _ _=>M _));replace addr with (table+Z.of_nat(128+8*i)) by (unfold addr;lia).
   exact (eq_trans (load_loaded 8 s table (128+8*i) rom ROM ltac:(lia)) Value). }
 set (v:=with_pc (set_vec u (16+i)%nat (fun _=>iv_word i)) next).
 assert (Path:checked_path (within (table+128) 64) readonly (a+Z.of_nat(iv_site i)) [iv pc ro i] u v).
 { eapply (next_at _ _ a _ (Z.of_nat(iv_site(S i))) _ _ _ v);
   [rewrite <-Nat2Z.inj_add,Width;reflexivity|exact PC| | |constructor].
   - refine (single_span _ (w64(next+(ro+128+8*Z.of_nat i-(pc+Z.of_nat(iv_site(S i)))))) 8 _).
     rewrite Addr;apply span_within;unfold addr;lia.
   - unfold iv;cbn [exec ea];fold next;rewrite Addr,Word;reflexivity. }
 exists v;split.
 - eapply (path_in_image _ _ a code (iv_site i) _ _ _ Path Valid Room Bytes);[|exact Lo|exact Hi|intros;reflexivity].
   intros j J;rewrite M;apply Map,J.
 - split;[reflexivity|split;[repeat split;reflexivity|split]].
   + intros;unfold v;rewrite lane_with_pc,lane_set_vec_same;rewrite <-Word;apply w64_small,load8_range.
   + intros z j Diff;unfold v;rewrite lane_with_pc,lane_set_vec_other by congruence;reflexivity.
Qed.

Import Image (pdisp, prefix_low, prefix_high).
Definition prefix_site i:=(172+length(flat_map (fun j=>flat_map encode (Image.prefix_ops j)) (seq 0 i)))%nat.
Definition prefix_link code:=forall i,(i<8)%nat ->
 encoded_at code (prefix_site i) (Image.prefix_ops i) /\
 (prefix_site i+length(encode(prefix_low i))+length(encode(prefix_high i))=prefix_site(S i))%nat.
Definition prefix_read s x:=within (reg s RSI) 256 x || within (reg s RDX) 256 x.
Definition prefix_word s i j:=if (j<?4)%nat then vload s (reg s RSI+pdisp i) j
 else vload s (reg s RDX+pdisp i) (j mod 4)%nat.

Theorem prefix_rows a code s : prefix_link code -> loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 ->
 reg s RSI+256<=2^64 -> reg s RDX+256<=2^64 -> rip s=w64(a+172) ->
 exists t,Guard.run (Guard.Permissions (within a (Z.of_nat(length code))) (prefix_read s)) readonly 16 s=Some t /\
 rip t=w64(a+286) /\ VectorRows.stored 8 (prefix_word s) s t 8.
Proof.
 intros Link Map Lo Hi EndsR EndsA At.
 refine (VectorRows.load_rows _ _ 8 8 2 (fun i=>a+Z.of_nat(prefix_site i)) (prefix_word s) s _ 8 ltac:(lia) At).
 intros i I u [G [M Same]] PC;destruct (Link i I) as [[Room [Bytes Valid]] Width].
 set (off:=Z.of_nat(prefix_site i)). set (mid:=off+Z.of_nat(length(encode(prefix_low i)))).
 set (last:=Z.of_nat(prefix_site(S i))).
 assert (Widths:mid+Z.of_nat(length(encode(prefix_high i)))=last) by (unfold mid,off,last;rewrite <-!Nat2Z.inj_add,Width;reflexivity).
 assert (EA:forall st g n next, (forall r,reg st r=reg s r) -> (g=RSI \/ g=RDX) -> 0<n ->
   ea st n next (Mem g None (disp_for n g (pdisp i)))=reg s g+pdisp i).
 { intros st g n next Reg Base N;cbn [ea];rewrite disp_value_for by exact N.
   rewrite Z.add_0_r,Reg;apply w64_small.
   pose proof (reg_range s g);unfold pdisp;destruct Base as [->| ->];lia. }
 assert (Read:forall g,g=RSI \/ g=RDX -> Guard.span_ok (prefix_read s) (reg s g+pdisp i) 32=true).
 { intros g Base;apply span_checked;pose proof (reg_range s g);unfold pdisp.
   split;[lia|split;[change (reg s g+32*Z.of_nat i+32<=2^64);destruct Base as [->| ->];lia|]].
   intros j J;unfold prefix_read;apply orb_true_iff;destruct Base as [->| ->];[left|right];unfold within;apply andb_true_iff;
     split;apply Z.leb_le || apply Z.ltb_lt;lia. }
 set (z:=(8+i)%nat). set (r:=reg s RSI+pdisp i). set (k:=reg s RDX+pdisp i).
 set (v:=with_pc (set_vec u z (fun j=>if (j<?4)%nat then vload u r j else 0)) (a+mid)).
 set (t:=with_pc (set_vec v z (fun j=>if Bool.eqb (4<=?j)%nat true then vload v k (j mod 4)%nat else lane v z j)) (a+last)).
 assert (R:ea u 1 (a+mid) (VectorMoves.core_mem 1 6 (pdisp i))=r) by (apply EA;auto;lia).
 assert (K:ea v 32 (a+last) (VectorMoves.core_mem 32 2 (pdisp i))=k) by (apply EA;auto;lia).
 assert (Path:checked_path (prefix_read s) readonly (a+off) [prefix_low i;prefix_high i] u t).
 { eapply (next_at _ _ a off mid _ _ _ v);[reflexivity|exact PC| | |].
   - refine (single_span _ (ea u 1 (a+mid) (VectorMoves.core_mem 1 6 (pdisp i))) 32 _);rewrite R;apply Read;auto.
   - unfold prefix_low;change (Some(with_pc (set_vec u z (fun j=>if (j<?4)%nat then
       vload u (ea u 1 (a+mid) (VectorMoves.core_mem 1 6 (pdisp i))) j else 0)) (a+mid))=Some v);now rewrite R.
   - eapply (next_at _ _ a mid last _ _ _ t);[exact Widths|reflexivity| | |constructor].
     + refine (single_span _ (ea v 32 (a+last) (VectorMoves.core_mem 32 2 (pdisp i))) 32 _);rewrite K;apply Read;auto.
     + unfold prefix_high;cbn [exec tuple];rewrite K;reflexivity. }
 exists t;split.
 - eapply (path_in_image _ _ a code (prefix_site i) _ _ _ Path Valid Room Bytes);[|exact Lo|exact Hi|intros;reflexivity].
   intros j J;rewrite M;apply Map,J.
 - split;[reflexivity|split;[repeat split;reflexivity|split]].
   + intros j J;fold z;unfold t;rewrite lane_with_pc,lane_set_vec_same.
     unfold prefix_word;fold r k;destruct (j<?4)%nat eqn:Side.
     * apply Nat.ltb_lt in Side;rewrite (proj2 (Nat.leb_gt 4 j) Side);cbn [Bool.eqb].
       unfold v;rewrite lane_with_pc,lane_set_vec_same,(proj2 (Nat.ltb_lt j 4) Side),w64_idem.
       unfold vload;rewrite (load_ext _ _ _ _ (fun _ _=>M _));apply w64_small,load8_range.
     * apply Nat.ltb_ge in Side;rewrite (proj2 (Nat.leb_le 4 j) Side);cbn [Bool.eqb].
       unfold vload;rewrite (load_ext _ v s _ (fun _ _=>M _));apply w64_small,load8_range.
   + intros b j Diff;unfold t,v;repeat first [rewrite lane_with_pc|rewrite lane_set_vec_other by exact Diff];reflexivity.
Qed.

Definition clear s g next:=with_pc (set_flags (set_reg s g 0) (Some true) (Some false)) next.
Local Lemma xor_self pol g next s : exec pol (ALUrr Xor W32 g g) next s=Some(clear s g next).
Proof. cbn [exec alu_result];rewrite Z.lxor_nilpotent;reflexivity. Qed.
Definition counters a s:=clear (clear s RSI (a+288)) R8 (a+291).
Lemma counters_run a code s : encoded_at code 286 Image.zero_counters ->
 loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 -> rip s=w64(a+286) ->
 Guard.run (Guard.Permissions (within a (Z.of_nat(length code))) (fun _=>false)) readonly 2 s=Some(counters a s).
Proof.
 intros [Room [Bytes Valid]] Map Lo Hi IP;unfold counters;eapply (path_in_image _ _ a code 286 Image.zero_counters);
   [|exact Valid|exact Room|exact Bytes|exact Map|exact Lo|exact Hi|intros;reflexivity].
 eapply (next_at _ _ a 286 288 _ _ _ (clear s RSI (a+288)));[reflexivity|exact IP|intros x n []|apply xor_self|].
 eapply (next_at _ _ a 288 291);[reflexivity|reflexivity|intros x n []|apply xor_self|constructor].
Qed.

(* Architectural state at the first block, expressed entirely at the entry
   and exit of initialization. The two 256-byte arrays need only be disjoint
   from the private stack. They may overlap each other. *)
Definition prefix_buffers s:=forall g,g=RSI \/ g=RDX ->
 reg s g+256<=2^64 /\ (reg s g+256<=CoreSetup.stack s \/ reg s RSP<=reg s g).
Record initialized (s t:state):Prop:=Initial {
 base_pointer : reg t RBP=CoreSetup.bp s;
 stack_pointer : reg t RSP=CoreSetup.stack s;
 message_pointers : reg t R9=reg s RCX;
 length_pointer : reg t R11=reg s R8;
 other_registers : forall g,g<>RBP -> g<>RSP -> g<>R9 -> g<>R11 -> g<>RSI -> g<>R8 -> reg t g=reg s g;
 counters_zero : reg t RSI=0 /\ reg t R8=0;
 masks : forall k j,kbit t k j=kbit s k j;
 iv_lanes : forall i j,(i<8)%nat -> (j<8)%nat -> lane t (16+i)%nat j=iv_word i;
 prefix_lanes : forall i j,(i<8)%nat -> (j<8)%nat -> lane t (8+i)%nat j=prefix_word s i j;
 length_words : forall i j,(i<3)%nat -> (j<8)%nat -> CoreSetup.saved_word s t i j=Frame.length_word (vload s (reg s R8) j) i;
 saved_rbp : load 8 t (CoreSetup.bp s)=reg s RBP;
 outside_stack : forall x,(x<CoreSetup.bp s \/ CoreSetup.bp s+8<=x) ->
 (x<CoreSetup.stack s+512 \/ CoreSetup.stack s+704<=x) -> byte t x=byte s x
}.
Definition reads s table x := CoreSetup.reads s table x || within (table+128) 64 x || prefix_read s x.
Definition native pc code ro rom:=forall slide pol s,let a:=slide+pc in let table:=slide+ro in
 loaded s a code -> 0<=a -> a+Z.of_nat(length code)<=2^64 ->
 loaded s table rom -> 0<=table -> table+Z.of_nat(length rom)<=2^64 ->
 (forall x,a<=x<a+Z.of_nat(length code) \/ table<=x<table+Z.of_nat(length rom) -> writable pol x=false) ->
 0<=CoreSetup.stack s -> (forall x,CoreSetup.stack s<=x<reg s RSP -> writable pol x=true) ->
 reg s R8+64<=2^64 -> (reg s R8+64<=CoreSetup.bp s \/ CoreSetup.bp s+8<=reg s R8) ->
 prefix_buffers s -> rip s=w64 a -> exists t,Guard.run (Guard.Permissions (within a (Z.of_nat(length code))) (reads s table)) pol 41 s=Some t /\ rip t=w64(a+291) /\ initialized s t.

Theorem checked pc code ro rom : CoreSetup.native pc code ro rom -> iv_link pc code ro rom ->
 prefix_link code -> encoded_at code 286 Image.zero_counters -> native pc code ro rom.
Proof.
 intros Setup IV Prefix Zeros slide pol s a table C Lo Hi R TL TH Protect Stack Allow LE Apart Buffers IP.
 destruct (Setup slide pol s C Lo Hi R TL TH Protect Stack Allow LE Apart IP) as (m & Pro & At & Ready).
 destruct Ready as [BP [SP [Msgs [Lengths [Other [Masks [Vectors [Lens [Saved Outside]]]]]]]]].
 pose proof (run_erases _ _ _ _ _ Pro) as SetupRun.
 assert (Code:loaded m a code) by (intros i I;rewrite (Policy.run_confined _ _ _ _ SetupRun _
   (Protect (a+Z.of_nat i) ltac:(left;lia)));apply C,I).
 assert (Data:loaded m table rom) by (intros i I;rewrite (Policy.run_confined _ _ _ _ SetupRun _
   (Protect (table+Z.of_nat i) ltac:(right;lia)));apply R,I).
 destruct (iv_rows pc code ro rom slide m IV Code Lo Hi Data TL TH At) as (u & IVRun & IVEnd & F & Words & Kept).
 destruct F as [G [M [K _]]].
 assert (CodeU:loaded u a code) by (intros i I;rewrite M;apply Code,I).
 assert (Ptrs:forall g,g=RSI \/ g=RDX -> reg u g=reg s g).
 { intros g B;rewrite G;apply Other;destruct B as [->| ->];discriminate. }
 destruct (prefix_rows a code u Prefix CodeU Lo Hi ltac:(rewrite Ptrs by auto;apply Buffers;auto)
   ltac:(rewrite Ptrs by auto;apply Buffers;auto) IVEnd) as (v & PrefixRun & End & F & Rows & Keep).
 destruct F as [Gv [Mv [Kv _]]].
 assert (CodeV:loaded v a code) by (intros i I;rewrite Mv;apply CodeU,I).
 pose proof (counters_run a code v Zeros CodeV Lo Hi End) as Zero.
 set(exec_ok:=within a (Z.of_nat(length code))).
 assert (Weaken:forall small n x y,(forall b,small b=true -> reads s table b=true) ->
   Guard.run (Guard.Permissions exec_ok small) readonly n x=Some y ->
   Guard.run (Guard.Permissions exec_ok (reads s table)) pol n x=Some y).
 { intros small n x y Sub;eapply run_weaken;[intros b Bad;discriminate Bad|auto|exact Sub]. }
 exists (counters a v);split.
 - eapply (run_append _ pol 15 26).
   + eapply (run_weaken_reads _ (CoreSetup.reads s table));[intros x X;unfold reads;now rewrite X|exact Pro].
   + eapply (run_append _ pol 8 18).
     * eapply (Weaken (within (table+128) 64));[intros x X;unfold reads;now rewrite X,orb_true_r|exact IVRun].
     * eapply (run_append _ pol 16 2).
       -- eapply (Weaken (prefix_read u));[|exact PrefixRun].
          intros x X;unfold prefix_read in X;rewrite !Ptrs in X by auto;unfold reads;apply orb_true_iff;now right.
       -- eapply (Weaken (fun _=>false));[intros x X;discriminate X|exact Zero].
 - split;[reflexivity|].
   assert (Regs:forall g,g<>R8 -> g<>RSI -> reg (counters a v) g=reg m g).
   { intros g A B;unfold counters,clear;repeat first [rewrite reg_with_pc|rewrite reg_set_flags|
       rewrite reg_set_reg_other by congruence];now rewrite Gv,G. }
   assert (Frame:forall x,byte (counters a v) x=byte m x) by (intro x;change (byte v x=byte m x);now rewrite Mv,M).
   assert (Original:forall g i j,(g=RSI \/ g=RDX) -> (i<8)%nat -> (j<4)%nat ->
     vload u (reg u g+pdisp i) j=vload s (reg s g+pdisp i) j).
   { intros g i j B I J;rewrite Ptrs by exact B;unfold vload;rewrite (load_ext _ _ _ _ (fun _ _=>M _));apply load_ext.
     intros b Bound;apply Outside;destruct (Buffers g B) as [_ Disj];
       unfold CoreSetup.stack,CoreSetup.bp,pdisp in *;
       pose proof(Z.mod_pos_bound (reg s RSP-8) 64 ltac:(lia));destruct Disj;lia. }
   constructor.
   + rewrite Regs by discriminate;exact BP.
   + rewrite Regs by discriminate;exact SP.
   + rewrite Regs by discriminate;exact Msgs.
   + rewrite Regs by discriminate;exact Lengths.
   + intros g B P N L SI E;rewrite Regs by assumption;apply Other;assumption.
   + unfold counters,clear;autorewrite with reads;split;reflexivity.
   + intros k j;change (kbit v k j=kbit s k j);rewrite Kv,K;apply Masks.
   + intros i j I J;change (lane v (16+i)%nat j=iv_word i);rewrite Keep by lia;apply Words;assumption.
   + intros i j I J;change (lane v (8+i)%nat j=prefix_word s i j);rewrite Rows by assumption.
     unfold prefix_word;destruct (j<?4)%nat eqn:B.
     * apply Original;auto;now apply Nat.ltb_lt.
     * apply Original;auto;apply Nat.mod_upper_bound;lia.
   + intros;unfold CoreSetup.saved_word;rewrite (load_ext _ _ _ _ (fun _ _=>Frame _));apply Lens;assumption.
   + rewrite (load_ext _ _ _ _ (fun _ _=>Frame _));exact Saved.
   + intros x X Y;rewrite Frame;apply Outside;assumption.
Qed.
