(* The same SHA store policy covers every iteration and its internal calls.
   Array pointers and message bytes can therefore always be read back from
   the original entry state, including after publication of finished lanes. *)
From Coq Require Import List ZArith NArith Bool Lia Strings.Byte.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Memory Reads Program Access.
From Machine.core.theory Require Policy Images Calls.
From Machine Require sym.cursors.StateView sym.cursors.Related.
From Machine Require sym.regions.FlatMemory sym.regions.MemoryGeometry sym.regions.ByteMemory.
From Ed25519Simd.Sha512Challenge Require Rows Loader Frame CoreSetup CoreInitial Output MixedRows RowDispatch RowCall.
From SHA512 Require Spec.
Local Open Scope Z_scope.

Definition policy s:=Policy (fun x=>within (CoreSetup.stack s-8) (reg s RSP-CoreSetup.stack s+8) x ||
 within (reg s RDI) 512 x).
(* All read permissions are fixed at the external entry. The descriptor
   arrays may contain arbitrary pointers for lanes with zero message bytes. *)
Import ListNotations.
Definition regions s table : list (Z*Z) :=
 [(table,832);(reg s RSI,256);(reg s RDX,256);(reg s RCX,64);(reg s R8,64);
  (CoreSetup.stack s-8,reg s RSP-CoreSetup.stack s+16)].
Definition message_region s j :=
 (load 8 s (reg s RCX+8*Z.of_nat j),load 8 s (reg s R8+8*Z.of_nat j)).
Definition readable s table x:=existsb (fun '(a,n)=>within a n x)
 (regions s table ++ map (message_region s) (seq 0 8)).
Definition permissions s code a table:=RowDispatch.permissions code a (readable s table).

Lemma region_read s table base n x : In (base,n) (regions s table) ->
 within base n x=true -> readable s table x=true.
Proof.
 intros I Hit;unfold readable;apply existsb_exists;exists (base,n);split;[apply in_or_app;auto|exact Hit].
Qed.
Lemma table_read s table base n x : table<=base -> base+n<=table+832 ->
 within base n x=true -> readable s table x=true.
Proof. intros L H Hit;eapply (region_read _ _ table 832);[now left|eapply within_included;eassumption]. Qed.
Lemma stack_read s table base n x : CoreSetup.stack s-8<=base -> base+n<=reg s RSP+8 ->
 within base n x=true -> readable s table x=true.
Proof.
 intros L H Hit;eapply (region_read _ _ (CoreSetup.stack s-8));[cbn [regions In];tauto|].
 eapply within_included;[exact L| |exact Hit];lia.
Qed.
Lemma message_read s table j x : (j<8)%nat ->
 within (fst(message_region s j)) (snd(message_region s j)) x=true -> readable s table x=true.
Proof.
 intros J Hit;unfold readable;apply existsb_exists;exists (message_region s j);split.
 - apply in_or_app;right;apply in_map,in_seq;lia.
 - exact Hit.
Qed.
Lemma initialized_reads s table x : CoreInitial.reads s table x=true -> readable s table x=true.
Proof.
 unfold CoreInitial.reads,CoreSetup.reads,CoreInitial.prefix_read;rewrite !orb_true_iff.
 intros [[[Len|Bias]|IV]|[R|A]].
 - eapply (region_read _ _ (reg s R8) 64);[cbn [regions In];tauto|exact Len].
 - eapply table_read;[| |exact Bias];lia.
 - eapply table_read;[| |exact IV];lia.
 - eapply (region_read _ _ (reg s RSI) 256);[cbn [regions In];tauto|exact R].
 - eapply (region_read _ _ (reg s RDX) 256);[cbn [regions In];tauto|exact A].
Qed.
Definition placement s a code ro:=Frame.placement (StateView.cpu s) a (Z.of_nat(length (A:=Z) code)) ro.
Definition source s:=Frame.source (StateView.cpu s).
Lemma writable_at s x : writable (policy s) x=true <-> Frame.writable (StateView.cpu s) x.
Proof.
 change (within (CoreSetup.stack s-8) (reg s RSP-CoreSetup.stack s+8) x || within (reg s RDI) 512 x=true <->
   CoreSetup.stack s-8<=x<reg s RSP \/ reg s RDI<=x<reg s RDI+512).
 unfold within;rewrite orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt;lia.
Qed.
Lemma immutable s a n : source s a n -> forall x,a<=x<a+n -> writable (policy s) x=false.
Proof.
 intros [_ [->|[A B]]] x Bound;[lia|]. apply Bool.not_true_is_false;rewrite writable_at.
 change (~(CoreSetup.stack s-8<=x<reg s RSP \/ reg s RDI<=x<reg s RDI+512)).
 change (ByteRanges.disjoint (reg s RDI) 512 a n) in A.
 change (ByteRanges.disjoint (CoreSetup.stack s-8) (reg s RSP-CoreSetup.stack s+8) a n) in B.
 unfold ByteRanges.disjoint in *;lia.
Qed.

Section Entry.
Variables (s:state) (a ro:Z) (code:list Z).
Hypothesis layout : placement s a code ro.
Lemma initial pc rom slide : a=slide+pc -> (length rom=832)%nat ->
 CoreInitial.native pc code (ro-slide) rom -> loaded s a code -> loaded s ro rom -> rip s=w64 a ->
 exists t,RowDispatch.Guard.run (permissions s code a ro) (policy s) 41 s=Some t /\ rip t=w64(a+291) /\ CoreInitial.initialized s t.
Proof.
 intros A Size Start Code ROM IP. pose proof (Frame.image_fits _ _ _ _ layout) as [Text [Data Al]].
 pose proof (Frame.tables_fit _ _ _ _ layout) as [RS [DS [MS LS]]].
 pose proof (Frame.stack_fits _ _ _ _ layout) as [Lo Hi].
 change (0<=CoreSetup.stack s-8) in Lo.
 assert (Src:forall g,g=RSI \/ g=RDX -> source s (reg s g) 256) by (intros g [->| ->];assumption).
 assert (Buffers:CoreInitial.prefix_buffers s).
 { intros g B;destruct (Src g B) as [[_ End] [Bad|[_ D]]];[discriminate|].
   split;[exact End|]. change (ByteRanges.disjoint (CoreSetup.stack s-8) (reg s RSP-CoreSetup.stack s+8) (reg s g) 256) in D.
   unfold ByteRanges.disjoint in D;lia. }
 assert (L:source s (reg s R8) 64) by exact LS.
 destruct L as [[_ Limit] [Bad|[_ Disjoint]]];[discriminate|].
 change (ByteRanges.disjoint (CoreSetup.stack s-8) (reg s RSP-CoreSetup.stack s+8) (reg s R8) 64) in Disjoint.
 assert (Separate:reg s R8+64<=CoreSetup.bp s \/ CoreSetup.bp s+8<=reg s R8).
 { pose proof (Z.mod_pos_bound (CoreSetup.bp s) 64 ltac:(lia));unfold ByteRanges.disjoint,CoreSetup.stack,CoreSetup.bp in *;lia. }
 destruct Text as [TR Rest];destruct Data as [DR RestD];destruct TR as [TL TH];destruct DR as [RL RH].
 specialize (Start slide (policy s) s);cbv zeta in Start.
 rewrite <-A in Start;replace (slide+(ro-slide)) with ro in Start by ring.
 assert (Begin:exists t,RowDispatch.Guard.run (RowDispatch.permissions code a (CoreInitial.reads s ro))
    (policy s) 41 s=Some t /\ rip t=w64(a+291) /\ CoreInitial.initialized s t).
 { apply Start;try assumption;try lia.
   - intros x [X|X];[apply (immutable _ _ _ (conj (conj TL TH) Rest) x X)|
   apply (immutable _ _ _ (conj (conj RL RH) RestD));now rewrite Size in X].
   - intros x X;apply writable_at;left;change (CoreSetup.stack s-8<=x<reg s RSP);lia. }
 destruct Begin as (t & Run & End);exists t;split;[|exact End].
 eapply (run_weaken_reads _ (CoreInitial.reads s ro));[apply initialized_reads|exact Run].
Qed.

Definition sources t:=forall addr size,source s addr size -> forall x,addr<=x<addr+size -> byte t x=byte s x.
Lemma images rom t : length rom=832%nat -> loaded s a code -> loaded s ro rom -> sources t ->
 loaded t a code /\ loaded t ro rom.
Proof.
 intros Size Text Literal Kept;destruct (Frame.image_fits _ _ _ _ layout) as [Code [ROM _]];split.
 - intros i I;rewrite (Kept _ _ Code) by lia;apply Text,I.
 - intros i I;rewrite (Kept _ _ ROM) by (rewrite Size in I;lia);apply Literal,I.
Qed.
Lemma after {perm} n t : RowDispatch.Guard.run perm (policy s) n s=Some t -> sources t.
Proof. intros Run;apply run_erases in Run;intros addr size Area x At;unfold byte;rewrite (Policy.run_confined _ _ _ _ Run x (immutable _ _ _ Area x At));reflexivity. Qed.
Lemma pushed t next : sources t -> reg t RSP=CoreSetup.stack s -> sources (RowCall.pushed t next).
Proof.
 intros Before SP addr size Area x At.
 pose proof (immutable _ _ _ Area x At) as Outside.
 assert (Room:8<=reg t RSP) by (pose proof(Frame.stack_fits _ _ _ _ layout) as [Lo _];
   change (0<=CoreSetup.stack s-8) in Lo;lia).
 assert (Slot:Calls.slot t=reg t RSP-8) by (unfold Calls.slot;apply w64_small;pose proof(reg_range t RSP);lia).
 transitivity (byte t x);[|apply (Before addr size Area x At)].
 eapply (byte_store_out State.open t (Calls.slot t) 8 (byte_of next));[unfold store;now rewrite permitted_open|].
 apply Bool.not_true_iff_false in Outside;rewrite writable_at in Outside.
 change (~(CoreSetup.stack s-8<=x<reg s RSP \/ reg s RDI<=x<reg s RDI+512)) in Outside.
 pose proof (Z.mod_pos_bound (CoreSetup.bp s) 64 ltac:(lia)).
 rewrite Slot,SP;unfold CoreSetup.stack,CoreSetup.bp in *;lia.
Qed.
Variables (t:state).
Hypothesis original:sources t.
Lemma source_word addr size x : source s addr size -> addr<=x -> x+8<=addr+size ->
 load 8 t x=load 8 s x.
Proof. intros Area Lo Hi;apply load_ext;intros i I;apply (original addr size);auto;lia. Qed.

Local Lemma address_ok g j : reg s g+64<=2^64 -> (j<8)%nat -> w64(reg s g+8*Z.of_nat j)=reg s g+8*Z.of_nat j.
Proof. intros;apply w64_small;pose proof(reg_range s g);lia. Qed.

Lemma arrays j : (j<8)%nat -> reg t R11=reg s R8 -> reg t R9=reg s RCX ->
 RowDispatch.row_length t j=Output.message_length (StateView.cpu s) j /\
 RowDispatch.row_pointer t j=load 8 s (reg s RCX+8*Z.of_nat j).
Proof.
 intros J L P;destruct (Frame.tables_fit _ _ _ _ layout) as [_ [_ [Ptrs Lens]]].
 unfold RowDispatch.row_length,RowDispatch.row_pointer,RowDispatch.address;rewrite L,P;rewrite !address_ok by (exact (proj2(proj1 Ptrs)) || exact (proj2(proj1 Lens)) || exact J);split.
 - rewrite (source_word (reg s R8) 64 _ Lens) by lia.
   apply (Related.rd_word _ _ _ _ (StateView.words s) (StateView.represents s)).
 - apply (source_word (reg s RCX) 64 _ Ptrs);lia.
Qed.

Lemma fits j : (j<8)%nat -> reg t R11=reg s R8 -> reg t R9=reg s RCX ->
 MixedRows.fits t j.
Proof.
 intros J L P;destruct (arrays j J L P) as [Length Pointer].
 destruct (Frame.tables_fit _ _ _ _ layout) as [_ [_ [[[PL PH] _] [[LL LH] _]]]].
 change (reg s RCX+64<=2^64) in PH;change (reg s R8+64<=2^64) in LH.
 destruct (Frame.slices_fit _ _ _ _ layout j J) as [Size [[Low High] _]].
 rewrite <-(Related.rd_word _ _ _ _ (StateView.words s) (StateView.represents s)) in Low,High.
 change (0<=load 8 s (reg s RCX+8*Z.of_nat j)) in Low.
 change (load 8 s (reg s RCX+8*Z.of_nat j)+Output.message_length (StateView.cpu s) j<=2^64) in High.
 unfold MixedRows.fits,RowDispatch.address;rewrite L,P,!address_ok by assumption. split;[lia|].
 intros Positive;split;[lia|]. unfold RowDispatch.msg,RowDispatch.used;rewrite Length,Pointer.
 rewrite Length in Positive. destruct (Z.eq_dec (load 8 s (reg s RCX+8*Z.of_nat j)+reg t R8) (2^64)) as [Edge|Below].
 - rewrite Edge;change (w64 (2^64)) with 0;lia.
 - rewrite w64_small;pose proof (reg_range t R8);lia.
Qed.
Lemma row_read j : (j<8)%nat -> reg t R11=reg s R8 -> reg t R9=reg s RCX ->
 forall x,RowDispatch.reads t j x=true -> readable s ro x=true.
Proof.
 intros J L P x;destruct (arrays j J L P) as [Length Ptr].
 destruct (Frame.tables_fit _ _ _ _ layout) as [_ [_ [Ptrs Lens]]];pose proof (proj2(proj1 Lens)) as LE;
   pose proof(proj2(proj1 Ptrs)) as PE.
 change (reg s R8+64<=2^64) in LE;change (reg s RCX+64<=2^64) in PE.
 unfold RowDispatch.reads;rewrite orb_true_iff,andb_true_iff,orb_true_iff.
 unfold RowDispatch.address at 1 2;rewrite L,P,!address_ok by assumption.
 intros [A|[_ [A|Message]]].
 - eapply (region_read _ _ (reg s R8) 64);[cbn [regions In];tauto|eapply within_included;[| |exact A];lia].
 - eapply (region_read _ _ (reg s RCX) 64);[cbn [regions In];tauto|eapply within_included;[| |exact A];lia].
 - unfold RowDispatch.msg,RowDispatch.used in Message;rewrite Length,Ptr in Message.
   set (len:=Output.message_length (StateView.cpu s) j) in *;set (ptr:=load 8 s (reg s RCX+8*Z.of_nat j)) in *.
   assert (SZ:load 8 s (reg s R8+8*Z.of_nat j)=len)
     by apply (Related.rd_word _ _ _ _ (StateView.words s) (StateView.represents s)).
   destruct (Frame.slices_fit _ _ _ _ layout j J) as [_ [[Lo Hi] _]].
   rewrite <-(Related.rd_word _ _ _ _ (StateView.words s) (StateView.represents s)) in Lo,Hi.
   change (0<=ptr) in Lo;change (ptr+len<=2^64) in Hi.
   apply within_spec in Message;pose proof (reg_range t R8).
   assert (Positive:0<len-reg t R8) by lia.
   rewrite w64_small in Message by lia.
   apply (message_read _ _ j _ J);unfold message_region;cbn [fst snd];fold ptr;rewrite SZ;apply within_spec;lia.
Qed.
Lemma message_byte j off k : (j<8)%nat -> (k<64)%nat ->
 reg t R11=reg s R8 -> reg t R9=reg s RCX -> reg t R8=Z.of_nat off ->
 Spec.low_byte (Z.to_N (RowDispatch.row t j k))=Loader.marked (Rows.msg_bytes (StateView.cpu s) j) (off+k).
Proof.
 intros J K L P Off;destruct (arrays j J L P) as [Len Ptr].
 set (e:=StateView.cpu s). set (m:=Rows.msg_bytes e j).
 set (p:=load 8 s (reg s RCX+8*Z.of_nat j)). set (len:=Output.message_length e j).
 assert (Pointer:Rows.pointer_at e (LinkedCalls.mem e) j=p) by
   (symmetry;apply (Related.rd_word _ _ _ _ (StateView.words s) (StateView.represents s))).
 assert (Size:length m=Z.to_nat len) by (unfold m,Rows.msg_bytes;apply Rows.input_length).
 destruct (Frame.slices_fit _ _ _ _ layout j J) as [Pos Slice].
 fold e len in Pos,Slice;change (source s (Rows.pointer_at e (LinkedCalls.mem e) j) len) in Slice.
 rewrite Pointer in Slice;pose proof (proj1 Slice) as [Lo Hi].
 assert (LenNat:Z.of_nat(length m)=len) by (rewrite Size,Z2Nat.id;lia).
 assert (Payload:(off+k<length m)%nat ->
   Spec.low_byte (Z.to_N (byte t (RowDispatch.msg t j+Z.of_nat k)))=nth (off+k) m x00).
 { intros B;unfold m,Rows.msg_bytes;rewrite Rows.input_nth by (fold m in B;rewrite Size in B;exact B).
   unfold RowDispatch.msg;rewrite Ptr,Off;fold p.
   rewrite w64_small by lia. unfold Rows.read_byte,Rows.byte_offset;rewrite Pointer,Nat2Z.inj_add.
   rewrite Z.add_assoc;rewrite (original p len Slice (p+Z.of_nat off+Z.of_nat k)) by lia;reflexivity. }
 unfold RowDispatch.row;rewrite Len,Off;fold e len m;unfold Loader.marked.
 destruct (Z.ltb_spec (len-Z.of_nat off) 0).
 - rewrite (proj2 (Nat.ltb_ge (off+k) (length m)) ltac:(lia)),(proj2 (Nat.eqb_neq (off+k) (length m)) ltac:(lia));reflexivity.
 - destruct (Z.ltb_spec (len-Z.of_nat off) 64).
   + destruct (Z.eqb_spec (Z.of_nat k) (len-Z.of_nat off)).
     * rewrite (proj2 (Nat.ltb_ge (off+k) (length m)) ltac:(lia)),(proj2 (Nat.eqb_eq (off+k) (length m)) ltac:(lia));reflexivity.
     * destruct (Z.ltb_spec (Z.of_nat k) (len-Z.of_nat off)).
       -- rewrite (proj2 (Nat.ltb_lt (off+k) (length m)) ltac:(lia));apply Payload;lia.
       -- rewrite (proj2 (Nat.ltb_ge (off+k) (length m)) ltac:(lia)),(proj2 (Nat.eqb_neq (off+k) (length m)) ltac:(lia));reflexivity.
   + rewrite (proj2 (Nat.ltb_lt (off+k) (length m)) ltac:(lia));apply Payload;lia.
Qed.
End Entry.

(* The assembly entry and the verified caller observe the same six argument
   registers and memory. Transfer just the spatial preconditions at the CALL. *)
Lemma placement_view s old carry bank a code ro : LinkedCalls.well_formed old -> Related.related old carry bank s ->
 Frame.placement old a (Z.of_nat(length code)) ro -> placement s a code ro.
Proof.
 intros W Match Layout;set (e:=StateView.cpu s).
 assert (R:forall g,LinkedCalls.regs e (Correspond.gn g)=LinkedCalls.regs old (Correspond.gn g)).
 { intro g;rewrite <-(Related.rd_reg _ _ _ _ (StateView.words s) (StateView.represents s)),
    <-(Related.rd_reg _ _ _ _ W Match);reflexivity. }
 assert (Word:forall p,ByteRanges.read_word (LinkedCalls.mem e) p=ByteRanges.read_word (LinkedCalls.mem old) p).
 { intro p;rewrite <-(Related.rd_word _ _ _ _ (StateView.words s) (StateView.represents s)),
     <-(Related.rd_word _ _ _ _ W Match);reflexivity. }
 assert (SP:Frame.sp e=Frame.sp old) by exact (R RSP).
 assert (Dst:Frame.dst e=Frame.dst old) by exact (R RDI).
 assert (Stack:Frame.frame e=Frame.frame old) by (unfold Frame.frame;now rewrite SP).
 assert (Source:forall p n,Frame.source e p n <-> Frame.source old p n)
   by (intros;unfold Frame.source;now rewrite Dst,SP,Stack).
 assert (Messages:forall j,Output.message_length e j=Output.message_length old j).
 { intros j;unfold Output.message_length;rewrite Word;pose proof (R R8) as L;
   change (LinkedCalls.regs e 8%nat=LinkedCalls.regs old 8%nat) in L;now rewrite L. }
 destruct Layout as [Room Out Image Tables Slices];change (Frame.placement e a (Z.of_nat(length code)) ro).
 constructor.
 - now rewrite SP,Stack.
 - now rewrite SP,Stack,Dst.
 - now rewrite !Source.
 - rewrite !Source. destruct Tables as [T1 [T2 [T3 T4]]].
   split;[change (Frame.source old (LinkedCalls.regs e (Correspond.gn RSI)) 256);now rewrite R|].
   split;[change (Frame.source old (LinkedCalls.regs e (Correspond.gn RDX)) 256);now rewrite R|].
   split;[change (Frame.source old (LinkedCalls.regs e (Correspond.gn RCX)) 64);now rewrite R|
     change (Frame.source old (LinkedCalls.regs e (Correspond.gn R8)) 64);now rewrite R].
 - intros j J;rewrite Source,Messages,Word;pose proof (R RCX) as P;change (LinkedCalls.regs e 1%nat=LinkedCalls.regs old 1%nat) in P.
   rewrite P;apply Slices,J.
Qed.

Definition kept_registers:=cons RDI (RBX::R12::R13::R14::R15::nil).
Definition live g:=In g (RSP::RBP::R9::R11::kept_registers).
Definition saved_slot s x:=CoreSetup.stack s+512<=x<CoreSetup.stack s+704 \/ CoreSetup.bp s<=x<CoreSetup.bp s+8.
Record context (s t:state):Prop:=Context {
 stack_frame : reg t RSP=CoreSetup.stack s /\ reg t RBP=CoreSetup.bp s;
 array_registers : reg t R9=reg s RCX /\ reg t R11=reg s R8;
 caller_registers : forall g,In g kept_registers -> reg t g=reg s g;
 lengths : forall i j,(i<3)%nat -> (j<8)%nat -> CoreSetup.saved_word s t i j=Frame.length_word (vload s (reg s R8) j) i;
 saved_frame : load 8 t (CoreSetup.bp s)=reg s RBP
}.
Lemma transfer s t u : context s t -> (forall g,live g -> reg u g=reg t g) ->
 (forall x,saved_slot s x -> byte u x=byte t x) -> context s u.
Proof.
 intros [[SP BP] [Ptr Len] Reg Words Saved] G M;constructor.
 - rewrite !G by (unfold live;cbn;auto);auto.
 - rewrite !G by (unfold live;cbn;auto);auto.
 - intros g K;rewrite G by (unfold live;cbn;auto);auto.
 - intros i j I J;rewrite <-Words by assumption;apply load_ext;intros k K;apply M;left;lia.
 - rewrite <-Saved;apply load_ext;intros k K;apply M;right;lia.
Qed.
Lemma stack_below s : CoreSetup.stack s+704<=CoreSetup.bp s.
Proof. unfold CoreSetup.stack;pose proof (Z.mod_pos_bound (CoreSetup.bp s) 64 ltac:(lia));lia. Qed.
Lemma stack_aligned s : CoreSetup.stack s mod 64=0.
Proof.
 unfold CoreSetup.stack;replace (CoreSetup.bp s-CoreSetup.bp s mod 64-704) with ((CoreSetup.bp s/64-11)*64)
   by (pose proof (Z.div_mod (CoreSetup.bp s) 64 ltac:(lia));lia);apply Z.mod_mul;lia.
Qed.

Lemma push_policy s a code ro t : placement s a code ro -> reg t RSP=CoreSetup.stack s ->
 Policy.includes (policy s) (RowCall.stack_policy t).
Proof.
 intros Layout Top x W;change (within (Calls.slot t) 8 x=true) in W.
 unfold within in W;apply andb_true_iff in W as [A B];apply Z.leb_le in A;apply Z.ltb_lt in B.
 pose proof (Frame.stack_fits _ _ _ _ Layout) as [SL _];change (0<=CoreSetup.stack s-8) in SL.
 unfold Calls.slot in A,B;rewrite w64_small in A,B by (rewrite Top;pose proof(reg_range t RSP);lia).
 apply writable_at;left;change (CoreSetup.stack s-8<=x<reg s RSP);
   pose proof(stack_below s);unfold CoreSetup.bp in *;lia.
Qed.
Lemma call_reads s a code table t next : placement s a code table -> sources s (RowCall.pushed t next) ->
 reg t RSP=CoreSetup.stack s -> reg t R11=reg s R8 -> reg t R9=reg s RCX ->
 forall x,RowCall.reads t next x=true -> readable s table x=true.
Proof.
 intros Layout Orig SP Len Ptr x;unfold RowCall.reads;rewrite !orb_true_iff;intros [[Lengths|Rows]|Stack].
 - rewrite Len in Lengths;eapply (region_read s table (reg s R8) 64 x);[cbn [regions In];tauto|exact Lengths].
 - apply existsb_exists in Rows as [j [J Read]];apply in_seq in J.
   eapply (row_read _ _ _ _ Layout _ Orig j ltac:(lia) Len Ptr x Read).
 - pose proof(Frame.stack_fits _ _ _ _ Layout) as [Room _];change (0<=CoreSetup.stack s-8) in Room.
   unfold Calls.slot in Stack;rewrite SP,w64_small in Stack by (pose proof(reg_range t RSP);lia).
   eapply stack_read;[| |exact Stack];pose proof(stack_below s);unfold CoreSetup.bp in *;lia.
Qed.
Lemma pushed_byte t next x : 8<=reg t RSP -> (x<reg t RSP-8 \/ reg t RSP<=x) ->
 byte (RowCall.pushed t next) x=byte t x.
Proof.
 intros Room Away;eapply (byte_store_out State.open t (Calls.slot t) 8 (byte_of next)).
 - unfold store;now rewrite permitted_open.
 - unfold Calls.slot;rewrite w64_small by (pose proof(reg_range t RSP);lia);lia.
Qed.

Lemma return_word s a code ro n t : placement s a code ro ->
 RowDispatch.Guard.run (permissions s code a ro) (policy s) n s=Some t ->
 load 8 t (reg s RSP)=load 8 s (reg s RSP).
Proof.
 intros Layout Run;apply run_erases in Run;apply load_ext;intros k K;unfold byte;rewrite (Policy.run_confined _ _ _ _ Run);[reflexivity|].
 apply Bool.not_true_is_false;rewrite writable_at.
 change (~(CoreSetup.stack s-8<=reg s RSP+Z.of_nat k<reg s RSP \/ reg s RDI<=reg s RSP+Z.of_nat k<reg s RDI+512)).
 pose proof (proj2 (Frame.out_fits _ _ _ _ Layout)) as Disj.
 change (ByteRanges.disjoint (reg s RDI) 512 (CoreSetup.stack s-8) (reg s RSP-CoreSetup.stack s+16)) in Disj.
 pose proof (stack_below s);unfold CoreSetup.bp,ByteRanges.disjoint in *;lia.
Qed.
