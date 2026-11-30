(* The two physical half-blocks in ZMM0–15 at the entry to trailer insertion. *)
From Coq Require Import List ZArith NArith Bool Lia Strings.Byte.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Memory Reads Octets Program Access BlockWalk.
From Machine.core.theory Require Policy Images VectorRows Calls.
From Machine Require sym.cursors.StateView.
From SHA512 Require Spec.
From Ed25519Simd.Sha512Challenge Require Image CoreInitial CoreSetup CoreTranspose CallFrame RowCall RowLoader CoreTail RowFrame RowDispatch Frame Rows Loader Output Transpose.
Local Open Scope Z_scope.

Lemma prefix_octet s j k : (k<64)%nat -> vbyte (CoreInitial.prefix_word s j) k=
 if (k<?32)%nat then byte s (reg s RSI+Image.pdisp j+Z.of_nat k)
 else byte s (reg s RDX+Image.pdisp j+Z.of_nat (k-32)).
Proof.
 intros K;pose proof (Nat.div_mod k 8 ltac:(lia));pose proof (Nat.mod_upper_bound k 8 ltac:(lia));unfold vbyte,CoreInitial.prefix_word;destruct (k<?32)%nat eqn:Side.
 - apply Nat.ltb_lt in Side;rewrite (proj2 (Nat.ltb_lt (k/8) 4) ltac:(lia));apply vload_byte.
 - apply Nat.ltb_ge in Side;rewrite (proj2 (Nat.ltb_ge (k/8) 4) ltac:(lia)).
   assert (Quot:((k-32)/8=k/8-4)%nat).
   { symmetry;apply Nat.div_unique with (r:=(k mod 8)%nat);lia. }
   assert (Rem:((k-32) mod 8=k mod 8)%nat) by (pose proof(Nat.div_mod (k-32) 8 ltac:(lia));lia).
   replace (k/8 mod 4)%nat with ((k-32)/8)%nat by (rewrite Quot;apply Nat.mod_unique with (q:=1%nat);lia).
   replace (k mod 8)%nat with ((k-32) mod 8)%nat by exact Rem;apply vload_byte.
Qed.
Lemma prefix_input s t j k : CoreInitial.initialized s t -> (j<8)%nat -> (k<64)%nat ->
 Spec.low_byte (Z.to_N (vbyte (lane t (8+j)%nat) k))=
 Loader.marked (Output.challenge_input (StateView.cpu s) j) k.
Proof.
 intros Initial J K;rewrite <-(Rows.prefix_correct _ _ _ _ ltac:(intros lane L;repeat split;reflexivity) J K).
 assert (Word:vbyte (lane t (8+j)%nat) k=vbyte (CoreInitial.prefix_word s j) k)
   by (unfold vbyte;now rewrite (CoreInitial.prefix_lanes _ _ Initial) by (apply Nat.div_lt_upper_bound;lia) || assumption).
 rewrite Word,prefix_octet by exact K;unfold Rows.prefix_byte;destruct (k<?32)%nat;reflexivity.
Qed.

Definition link pc code ro:=RowCall.linked code 509 514 /\ forall first,first=0%nat \/ first=8%nat ->
 (CoreTranspose.start first+length(CoreTranspose.bytes (CoreTranspose.disp pc ro first) (Transpose.transpose first))=
 if Nat.eqb first 0 then 509 else 732)%nat.

Section Block.
Variables (pc ro slide:Z) (code rom:list Z) (entry:state).
Let a:=slide+pc. Let table:=slide+ro. Let pol:=CallFrame.policy entry.
Hypotheses (layout:CallFrame.placement entry a code table) (literal_size:length rom=832%nat)
 (text:loaded entry a code) (literal:loaded entry table rom) (sites:link pc code ro).
Variables (transpose:CoreTranspose.native pc code ro rom) (loader:RowLoader.native code).

Local Lemma maps t : CallFrame.sources entry t -> loaded t a code /\ loaded t table rom.
Proof. apply (CallFrame.images _ _ _ _ layout _ _ literal_size text literal). Qed.

Local Lemma half first u : (first=0%nat \/ first=8%nat) -> CallFrame.sources entry u ->
 rip u=w64(a+Z.of_nat(CoreTranspose.start first)) ->
 exists t,RowDispatch.Guard.run (CallFrame.permissions entry code a table) pol 33 u=Some t /\
 rip t=w64(a+Z.of_nat(if Nat.eqb first 0 then 509%nat else 732%nat)) /\ VectorRows.frame u t /\
 (forall r j,CoreTranspose.kept first r -> (j<8)%nat -> lane t r j=lane u r j) /\
 forall w j b,(w<8)%nat -> (j<8)%nat -> (b<8)%nat ->
 vbyte (lane t (first+w)%nat) (8*j+b)%nat=vbyte (lane u (8+j)%nat) (8*w+7-b)%nat.
Proof.
 intros F Source At;destruct (maps _ Source) as [Code ROM].
 destruct (Frame.image_fits _ _ _ _ layout) as [[[CL CH] _] [[[RL RH] _] Align]].
 destruct (transpose slide first u F Code CL CH RL ltac:(lia) Align ROM At)
   as (t & Run & End & Frame & Kept & Out).
 assert (Count:length(Transpose.transpose first)=33%nat) by (destruct F as [->| ->];reflexivity).
 exists t;split.
 { rewrite <-Count;eapply (run_weaken (RowDispatch.permissions code a (within table 64)) _ CoreTail.no_stores pol);
     [intros x Bad;discriminate Bad|intros x H;exact H| |exact Run].
   intros x H;eapply CallFrame.table_read;[| |exact H];lia. }
 split;[rewrite <- (proj2 sites first F),Nat2Z.inj_add;unfold a;now rewrite <-Z.add_assoc in End|].
 split;[exact Frame|split;[intros r j K J;apply lane_from_bytes;[intros i I;apply Kept;assumption|exact J]|exact Out]].
Qed.

Definition halves off s t:=
 rip t=w64(a+732) /\ reg t R8=w64(reg s R8+64) /\
 (forall g,RowFrame.saved g -> g<>R8 -> reg t g=reg s g) /\
 mem t=mem (RowCall.pushed s (a+514)) /\
 (forall z j,(16<=z<24)%nat -> (j<8)%nat -> lane t z j=lane s z j) /\
 forall w j b,(w<8)%nat -> (j<8)%nat -> (b<8)%nat ->
 vbyte (lane t w) (8*j+b)%nat=vbyte (lane s (8+j)%nat) (8*w+7-b)%nat /\
 Spec.low_byte (Z.to_N (vbyte (lane t (8+w)%nat) (8*j+b)%nat))=
 Loader.marked (Rows.msg_bytes (StateView.cpu entry) j) (off+(8*w+7-b))%nat.

Theorem both_halves off s : CallFrame.sources entry s -> reg s RSP=CoreSetup.stack entry ->
 reg s R11=reg entry R8 -> reg s R9=reg entry RCX -> reg s R8=Z.of_nat off ->
 Z.of_nat off+64<2^64 -> rip s=w64(a+291) ->
 exists n t,RowDispatch.Guard.run (CallFrame.permissions entry code a table) pol n s=Some t /\ halves off s t.
Proof.
 intros Source SP L P O Bound PC.
 destruct (half 0%nat s (or_introl eq_refl) Source PC) as (u & Upper & At & [G [M _]] & IV & Columns).
 assert (SourceU:CallFrame.sources entry u) by (intros addr size A x X;unfold byte;rewrite M;apply (Source _ _ A x X)).
 assert (Regs:forall g,reg u g=reg s g) by (intro g;unfold reg;now rewrite G).
 assert (Top:reg u RSP=CoreSetup.stack entry) by (now rewrite Regs).
 pose proof (CallFrame.pushed _ _ _ _ layout u (a+514) SourceU Top) as Borrowed.
 pose proof (Frame.stack_fits _ _ _ _ layout) as [SL SH];change (0<=CoreSetup.stack entry-8) in SL.
 pose proof (CallFrame.push_policy _ _ _ _ _ layout Top) as Subset.
 destruct (Frame.image_fits _ _ _ _ layout) as [Code _];destruct (proj1 Code) as [CL CH].
 destruct (Frame.tables_fit _ _ _ _ layout) as [_ [_ [_ Lens]]].
 assert (Length:reg s R11+64<=2^64) by (rewrite L;exact (proj2(proj1 Lens))).
 destruct (RowCall.call_return code 509 514 a u (proj1 sites) loader (proj1(maps _ SourceU)) CL CH At
   ltac:(lia) ltac:(intros i I;apply Bool.not_true_is_false;intro Bad;pose proof (Subset _ Bad) as Allowed;pose proof (CallFrame.immutable _ _ _ Code (a+Z.of_nat i) ltac:(lia)) as Denied;unfold pol in Allowed;congruence)
   ltac:(now rewrite Regs) ltac:(now rewrite Regs,O)
   ltac:(intros j J;eapply (CallFrame.fits _ _ _ _ layout _ Borrowed);[exact J|now rewrite <-L,<-Regs|now rewrite <-P,<-Regs]))
   as (n & back & Call & Ret & Restored & Offset & Mem & Saved & Vec & Msg).
 assert (SourceB:CallFrame.sources entry back) by
   (intros addr size A x X;unfold byte;rewrite Mem;apply (Borrowed _ _ A x X)).
 destruct (half 8%nat back (or_intror eq_refl) SourceB ltac:(rewrite Ret;apply eq_sym,w64_small;destruct sites as [[Extent _] _];lia))
   as (t & Lower & End & [Gt [Mt _]] & Kept & Final).
 assert (FinalRegs:forall g,reg t g=reg back g) by (intro;unfold reg;now rewrite Gt).
 exists (33+(n+33))%nat,t;split.
 - eapply run_append;[exact Upper|]. eapply run_append;[|exact Lower].
   eapply (run_weaken (RowDispatch.permissions code a (RowCall.reads u (a+514))) _ _ pol _ Subset);
     [intros x X;exact X| |exact Call].
   eapply (CallFrame.call_reads _ _ _ _ _ _ layout Borrowed Top);now rewrite Regs.
 - split;[exact End|split;[now rewrite FinalRegs,Offset,Regs|split]].
   + intros g A N;rewrite FinalRegs;destruct (gpr_eqb g RSP) eqn:Is.
     * apply gpr_eqb_eq in Is;subst;now rewrite Restored,Regs.
     * rewrite Saved,Regs;auto;intro E;subst;discriminate Is.
   + split.
     * rewrite Mt,Mem;unfold RowCall.pushed;cbn [mem with_mem];unfold Calls.slot;rewrite Regs,M;reflexivity.
     * split.
       -- intros z j Z J;rewrite Kept,Vec,IV;try exact J;unfold CoreTranspose.kept;intuition lia.
       -- intros w j b W J B;split.
          ++ rewrite vbyte_at by exact B;rewrite Kept by (unfold CoreTranspose.kept;intuition lia).
             rewrite Vec by lia;rewrite <-vbyte_at by exact B;apply (Columns w j b W J B).
          ++ rewrite Final,Msg by lia. apply (CallFrame.message_byte _ _ _ _ layout _ Borrowed);[exact J|lia|exact (eq_trans (Regs R11) L)|exact (eq_trans (Regs R9) P)|exact (eq_trans (Regs R8) O)].
Qed.
End Block.

Record prepared (s t:state):Prop:=Prepared {
 frame : CallFrame.context s t;
 block_counters : reg t RSI=0 /\ reg t R8=64;
 chaining : forall w j,(w<8)%nat -> (j<8)%nat -> lane t (16+w)%nat j=CoreInitial.iv_word w;
 block_bytes : forall w j b,(w<16)%nat -> (j<8)%nat -> (b<8)%nat ->
   Spec.low_byte (Z.to_N (vbyte (lane t w) (8*j+b)%nat))=
   Loader.marked (Output.challenge_input (StateView.cpu s) j) (8*w+7-b)%nat
}.
Definition native pc code ro rom:=forall slide s,let a:=slide+pc in let table:=slide+ro in
 CallFrame.placement s a code table -> loaded s a code -> loaded s table rom -> rip s=w64 a ->
 exists n t,RowDispatch.Guard.run (CallFrame.permissions s code a table) (CallFrame.policy s) n s=Some t /\ rip t=w64(a+732) /\ prepared s t.
Theorem checked pc code ro rom : link pc code ro -> length rom=832%nat -> CoreInitial.native pc code ro rom ->
 CoreTranspose.native pc code ro rom -> RowLoader.native code -> native pc code ro rom.
Proof.
 intros Sites Size Start Trans Rows slide s a table Layout Code ROM IP.
 assert (S:CoreInitial.native pc code (table-slide) rom) by (replace (table-slide) with ro by (unfold table;ring);exact Start).
 destruct (CallFrame.initial _ _ _ _ Layout pc rom slide eq_refl Size S Code ROM IP) as (u & First & At & Frame).
 pose proof (CoreInitial.stack_pointer _ _ Frame) as SP;pose proof (CoreInitial.counters_zero _ _ Frame) as [Counter Off].
 destruct (both_halves pc ro slide code rom s Layout Size Code ROM Sites Trans Rows 0%nat u
   (CallFrame.after _ _ _ First) SP (CoreInitial.length_pointer _ _ Frame) (CoreInitial.message_pointers _ _ Frame)
   Off ltac:(vm_compute;reflexivity) At)
   as (n & t & Body & End & Advance & Regs & Mem & IV & Words).
 exists (41+n)%nat,t;split;[eapply run_append;eassumption|split;[exact End|]].
 assert (Memory:forall q,CoreSetup.stack s<=q -> load 8 t q=load 8 u q).
 { intros q Q;rewrite (load_mem_eq _ _ _ _ Mem);apply load_ext;intros i I.
   apply CallFrame.pushed_byte;rewrite SP;pose proof (Frame.stack_fits _ _ _ _ Layout) as [Low _];
     change (0<=CoreSetup.stack s-8) in Low;lia. }
 constructor.
 - constructor.
   + rewrite !Regs by (unfold RowFrame.saved;intuition discriminate);split;[exact SP|apply (CoreInitial.base_pointer _ _ Frame)].
   + rewrite !Regs by (unfold RowFrame.saved;intuition discriminate);split;
     [exact (CoreInitial.message_pointers _ _ Frame)|exact (CoreInitial.length_pointer _ _ Frame)].
   + intros g [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite Regs by (unfold RowFrame.saved;intuition discriminate);
     apply (CoreInitial.other_registers _ _ Frame);discriminate.
   + intros w j W J;unfold CoreSetup.saved_word;rewrite Memory by lia;apply (CoreInitial.length_words _ _ Frame);assumption.
   + rewrite Memory;[apply (CoreInitial.saved_rbp _ _ Frame)|unfold CoreSetup.stack;pose proof(Z.mod_pos_bound (CoreSetup.bp s) 64 ltac:(lia));lia].
 - rewrite Regs,Advance,Off by (unfold RowFrame.saved;intuition discriminate);split;[exact Counter|reflexivity].
 - intros w j W J;rewrite IV by lia;apply (CoreInitial.iv_lanes _ _ Frame);assumption.
 - intros w j b W J B;destruct (Nat.lt_ge_cases w 8) as [High|Low].
   + rewrite (proj1 (Words w j b High J B));apply (prefix_input _ _ _ _ Frame);lia.
   + set (k:=(w-8)%nat);assert (K:(k<8)%nat) by (unfold k;lia).
     assert (Index:w=(8+k)%nat) by (unfold k;lia).
     rewrite Index,(proj2 (Words k j b K J B)).
     replace (8*(8+k)+7-b)%nat with (64+(8*k+7-b))%nat by lia.
     symmetry;apply (Rows.message_at _ _ 64);lia.
Qed.
