(* A short window copies eight descriptors, repeating the last live row.
   A full window reads the descriptors in place. The permissions on a
   window are fixed before either branch executes. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.ScalarBytes sym.cursors.WordSemantics
 sym.cursors.InstructionRoute sym.cursors.MappedFetch sym.regions.MemoryGeometry.
From Machine.core Require Bits State Instr Step.
From Machine.core.theory Require Access Basics BlockAccess Policy.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.FetchAccess sym.regions.RegionAccess.
From Ed25519Simd.VerifyBatch Require Import Image Return.
From Ed25519Simd.VerifyBatch Require ChunkRows StageAccess TailCopy.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition ranges base n f := [(base,40*ChunkRows.active n);(f+936,8);
 (f,if (n<?8)%nat then 320 else 0)].

Section Window.
Variables (pc o:Z) (dst:target->Z) (text:list Z) (e:cpu) (first n:nat).
Hypotheses (shape:matches pc dst text) (place:placement e) (fit:fits64 o (Z.of_nat(length text)))
 (ro:forall x,o<=x<o+Z.of_nat(length text) -> ~writable e x)
 (borrow:ChunkRows.readable e) (live:(0<n)%nat) (total:(first+n=Scatter.count e)%nat).
Local Notation base:=(ChunkRows.base e first).
Local Notation f:=(Rows.frame e).
Local Notation areas:=(ranges base n f).
Local Notation perm:=(StageAccess.permissions o text areas).
Local Notation certified:=(FetchAccess.checked perm (store_policy e) (writable e) o text).

Local Lemma frame_fit : fits64 f 960.
Proof. clear -place;destruct (stack_ok _ place) as [[L H] _];unfold fits64,Rows.frame,sp in *;lia. Qed.

Local Lemma block off k s cf pre :
 BlockAccess.operands perm (store_policy e) o text off k pre ->
 (forall ks c,well_formed s -> related s cf ks c -> pre c) ->
 certified k (ScalarBytes.State (Running off) s cf).
Proof.
 clear live total borrow shape place;intros Ops P;eapply FetchAccess.checked_block;[intro x;symmetry;apply store_policy_spec|
   exact fit|exact ro| |exact Ops|exact P].
 intros j J;apply Access.within_spec;lia.
Qed.

Local Ltac decode shape := BlockAccess.decode_operands_from Image.local_code
 ltac:(destruct shape as [<- _];reflexivity).
Local Ltac no_reads shape := eapply block with (pre:=fun _=>True);
 [decode shape;intros;apply BlockAccess.without_reads;repeat constructor|intros;exact I].

(* RSI remains the source of both loads. The following two instructions
   only store. The loop counter moves RSI after the copy has completed. *)
Local Lemma copy_reads a s cf : base<=a -> a+40<=base+40*ChunkRows.active n ->
 regs s 6%nat=a -> certified 4 (ScalarBytes.State (Running 639) s cf).
Proof.
 intros Low High SI. eapply block with (pre:=fun c=>State.reg c State.RSI=a).
 2:{ intros ks c W R;exact (eq_trans (rd_reg _ _ _ _ W R State.RSI) SI). }
 decode shape;intros c Ptr.
 destruct (proj1(ChunkRows.bounds e first n borrow live ltac:(lia))) as [L H].
 assert (Room:base+40*ChunkRows.active n<=2^64) by (unfold ChunkRows.active;lia).
 Local Ltac span Ptr :=
   unfold Access.data_allowed;cbn [G.operand_reads];apply Access.single_span;
   unfold Step.ea;cbn [Instr.tuple Step.disp_value];rewrite Ptr,Basics.w64_small by lia;
   eapply (RegionAccess.span_region areas base (40*ChunkRows.active n));[now left|lia|lia|lia|lia].
 eapply BlockAccess.follow_register with (src:=State.RSI) (dst:=State.RSI);
   [exact Ptr|span Ptr|intros u E;injection E as <-;reflexivity|clear c Ptr;intros c Ptr].
 split;[span Ptr|intros;apply BlockAccess.without_reads;repeat constructor].
Qed.

Local Lemma fill (Short:(n<8)%nat) (copies:linked text TailCopy.copy) (advance:linked text TailCopy.advance) :
 forall fuel j s cf,(fuel+j=8)%nat ->
 TailCopy.held f (TailCopy.source base (Z.of_nat n) j) (TailCopy.last base (Z.of_nat n)) j s ->
 certified (10*fuel+1) (ScalarBytes.State (Running (if (j=?8)%nat then 679 else 639)) s cf).
Proof.
 pose proof(proj1(ChunkRows.bounds e first n borrow live ltac:(lia))) as Fit.
 induction fuel as [|fuel IH];intros j s cf Left Held.
 - replace j with 8%nat by lia;no_reads shape.
 - assert (J:(j<8)%nat) by lia. rewrite (proj2(Nat.eqb_neq j 8) ltac:(lia)).
   set(a:=TailCopy.source base (Z.of_nat n) j) in *.
   assert (Row:base<=a /\ a+40<=base+40*Z.of_nat n) by (unfold a,TailCopy.source;lia).
   destruct (TailCopy.copied o text f a _ j s cf copies Held
      ltac:(unfold fits64 in *;lia) ltac:(pose proof frame_fit;unfold fits64 in *;lia))
     as (u & own & Copy & Next & _).
   destruct (TailCopy.counted o text f base (Z.of_nat n) j u cf advance J ltac:(lia) Fit Next)
     as (v & flags & Count & V & _).
   pose proof (MappedFetch.run_append _ _ _ _ _ Copy _ _ _ Count) as Turn; change (4+6)%nat with 10%nat in Turn.
   replace (10*S fuel+1)%nat with (10+(10*fuel+1))%nat by lia;apply FetchAccess.checked_append;[exact ro| |].
   + change (certified (4+6) (ScalarBytes.State (Running 639) s cf)).
     apply FetchAccess.checked_append;[exact ro| |].
     * apply (copy_reads a);[lia|unfold ChunkRows.active;rewrite Nat.min_l by lia;lia|exact (proj1(proj2(proj2 Held)))].
     * intros mid ws R;rewrite Copy in R;injection R as <- <-;no_reads shape.
   + intros mid ws R;rewrite Turn in R;injection R as <- <-;apply IH;[lia|exact V].
Qed.

Local Lemma guard s cf : ChunkRows.Selection.bound text -> regs s 12%nat=Z.of_nat n ->
 exists u flags,run 2 (ScalarBytes.fetch o text) (ScalarBytes.State (Running 56) s cf)=
 Some(ScalarBytes.State (Running (if (n<?8)%nat then 610 else 66)) u flags,[]).
Proof.
 intros Code Count;unfold ChunkRows.Selection.bound,ChunkRows.Selection.listing in Code.
 apply Forall_cons_iff in Code as [Cmp Code];apply Forall_cons_iff in Code as [Jump _].
 cbv beta iota in Cmp,Jump.
 assert (W:word (regs s 12%nat)=Z.of_nat n).
 { rewrite Count;apply word_fits;pose proof(proj1(initial_cpu _ place) 6%nat);unfold Scatter.count,BitWords.word64 in *;lia. }
 cbn [run];rewrite (fetch_at o text 56 _ _ _ _ ltac:(lia) Cmp);cbn [step].
 rewrite (fetch_at o text 60 _ _ _ _ ltac:(lia) Jump);cbn [step eval_condition option_map app].
 rewrite W;destruct (Nat.ltb_spec n 8);[rewrite (proj2(Z.ltb_lt (Z.of_nat n) 8) ltac:(lia))|rewrite (proj2(Z.ltb_ge (Z.of_nat n) 8) ltac:(lia))];
   do 2 eexists;reflexivity.
Qed.

Theorem choose s cf : ChunkRows.Selection.bound text -> TailWrites.bound text ->
 regs s 4%nat=f -> regs s 3%nat=base -> regs s 12%nat=Z.of_nat n ->
 certified (ChunkRows.length n) (ScalarBytes.State (Running 56) s cf).
Proof.
 intros Select Pad SP BX Count. destruct (guard s cf Select Count) as (g & carry & Guard).
 pose proof(proj1(ChunkRows.bounds e first n borrow live ltac:(lia))) as Fit.
 unfold ChunkRows.length;destruct (Nat.ltb_spec n 8) as [Short|Full].
 - destruct(ChunkRows.Selection.pad_code _ Select) as [Start Jump].
   destruct(TailCopy.started o text f base (Z.of_nat n) s cf Start ltac:(lia) Fit frame_fit SP BX Count)
     as (u & ws & Prefix & Held & _).
   change (certified (9+(80+1)) (ScalarBytes.State (Running 56) s cf)).
   apply FetchAccess.checked_append;[exact ro| |].
   + change (certified (2+7) (ScalarBytes.State (Running 56) s cf)).
     apply FetchAccess.checked_append;[exact ro|no_reads shape|].
     intros mid own R;rewrite Guard in R;injection R as <- <-;no_reads shape.
   + intros mid own R;rewrite Prefix in R;injection R as <- <-.
     destruct(TailCopy.linked_body _ Pad) as [Copies Next].
     exact (fill Short Copies Next 8 0 _ _ eq_refl Held).
 - change (certified (2+2) (ScalarBytes.State (Running 56) s cf)).
   apply FetchAccess.checked_append;[exact ro|no_reads shape|].
   intros mid own R;rewrite Guard in R;injection R as <- <-;no_reads shape.
Qed.

Theorem staged delta before s cf : StageAccess.bound text delta ->
 ChunkRows.selected e first n before s ->
 certified 42 (ScalarBytes.State (Running 82) s cf).
Proof.
 clear live total;intros Decode Chosen.
 set(row:=regs s 3%nat).
 assert (Area:In (row,320) areas).
 { unfold ranges;destruct (Nat.ltb_spec n 8) as [Short|Full].
   - unfold row;rewrite (ChunkRows.padded_base _ _ _ _ _ Chosen Short);do 2 right;now left.
   - unfold row;rewrite (ChunkRows.next_base _ _ _ _ _ Chosen Full);left;unfold ChunkRows.active.
     now rewrite Nat.min_r by lia. }
 eapply block;[exact (StageAccess.transpose _ _ _ _ _ row f Decode Area
   (or_intror (or_introl eq_refl)) (proj1(ChunkRows.row_area _ _ _ _ _ Chosen)) frame_fit)|].
 intros ks c W R;split;[exact (rd_reg _ _ _ _ W R State.RBX)|
   exact (eq_trans (rd_reg _ _ _ _ W R State.RSP) (proj1(ChunkRows.stack _ _ _ _ _ Chosen)))].
Qed.
End Window.
