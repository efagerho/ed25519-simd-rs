From Coq Require Import List ZArith Lia.
From Machine Require Import sym.regions.RegionResult sym.cursors.LinkedCalls sym.regions.ByteMemory sym.regions.MemoryGeometry core.theory.WriteTrace.
From Ed25519Simd.FullLadder Require Import LinkedBytes Program Operands Audit.
From Ed25519Simd.FullLadder Require StageEntry NativeSeed.
Import ListNotations. Local Open Scope Z_scope.

(* The caller consumes every column of the three operands from the same
   staged CPU that returned. The log includes the return-address push and
   the stores executed by all three transpose phases. *)
Definition stage_stores slide s u := StageEntry.stores (slide+entry_pc) (regs s 4%nat) s ++ SA.writes (slide+stage_pc) u.

Record first_stage_result slide s u (ip:Z) v : Prop := {
 at_continuation : ip=slide+entry_pc+54;
 restored_rsp : regs v 4%nat=base_of s;
 saved : forall r,In r SysV.sysv_saved -> regs v r=regs u r;
 point_pointer : regs v 3%nat=regs s 7%nat;
 returned_words : well_formed v;
 account : forall x,mem v x=WriteTrace.replay (mem s) (stage_stores slide s u) x;
 writes : confined (fun x=>regs s 4%nat-5032<=x<regs s 4%nat) (stage_stores slide s u);
 rows : forall k i j,(i<SA.columns k)%nat -> (j<8)%nat ->
   read_word (mem v) (base_of s+64*Z.of_nat(SA.first_row k+i)+8*Z.of_nat j)=
   table_row s j (affine k) (weight s j 31 k) i
}.

(* Staging reads the incoming pointer array, the two digit buffers, and
   table entries selected by those bytes. All lie outside the ladder's
   writable stack. This argument also applies to the later digit pairs. *)
Definition sources_unchanged s u := forall a n,In (a,n) (external_ranges s) ->
 forall x,a<=x<a+n -> mem u x=mem s x.
Definition stage_registers s pad pair u := forall r,In r [1;2;4;6;7;8;9]%nat ->
 regs u r=regs (entry_for pad s pair) r.

Lemma word_unchanged s u a n b : sources_unchanged s u -> In (a,n) (external_ranges s) ->
 a<=b -> b+8<=a+n -> read_word (mem u) b=read_word (mem s) b.
Proof.
 intros H I L R;apply (preserved_read 8 (fun x=>a<=x<a+n));[exact (H a n I)|intros k K;cbn in K;lia].
Qed.

Section Transfer.
Variables (s u:cpu) (pad:Z) (pair:nat).
Hypothesis (G:stage_registers s pad pair u) (Bytes:sources_unchanged s u) (Pair:(pair<32)%nat).
Local Notation model := (entry_for pad s pair).
Local Ltac arg G := rewrite G by (cbv [In];intuition congruence).
Lemma key_pointer j : (j<8)%nat -> SA.key_table u j=SA.key_table model j.
Proof.
 intro J;unfold SA.key_table;arg G;change (regs model 6%nat) with (regs s 6%nat).
 apply (word_unchanged s u (regs s 6%nat) 64);[exact Bytes|left;reflexivity|lia|lia].
Qed.
Lemma digit_value r j p : (r=1%nat \/ r=8%nat) -> (j<8)%nat -> 0<=p<=1 ->
 SA.digit u r j p=SA.digit model r j p.
Proof.
 intros [->| ->] J P;unfold SA.digit,SA.digit_addr;repeat arg G;f_equal.
 all: change (regs model 9%nat) with (Z.of_nat pair).
 - apply (Bytes (regs s 1%nat) 512);[do 2 right;left;reflexivity|].
   change (regs model 1%nat) with (regs s 1%nat);lia.
 - apply (Bytes (regs s 8%nat) 512);[do 3 right;left;reflexivity|].
   change (regs model 8%nat) with (regs s 8%nat);lia.
Qed.
Lemma placement_preserved pc len : SA.placement pc len model -> SA.placement pc len u.
Proof.
 intros [O Al Code Ret SP Ptr Key Base Dg PR Ds];constructor;unfold SA.source in *.
 all: try solve [repeat arg G;assumption].
 - intros j J;arg G;rewrite key_pointer by assumption;apply Key,J.
 - intros r [->| ->];repeat arg G;apply Dg;auto.
 - intros r j p R J P;rewrite digit_value by assumption;apply Ds;assumption.
Qed.
Lemma selected_address k j : (j<8)%nat -> SA.selected u k j=table_address s j (affine k) (weight s j pair k).
Proof.
 intro J;rewrite <-(selected_entry pad s pair k j);destruct k;unfold SA.selected,SA.parity;
 rewrite ?key_pointer,?digit_value by (auto;lia);repeat arg G;reflexivity.
Qed.
Lemma selected_data pc k i j : valid_inputs pc pad s -> (j<8)%nat -> (i<SA.columns k)%nat ->
 read_word (mem u) (SA.selected u k j+8*Z.of_nat i)=table_row s j (affine k) (weight s j pair k) i.
Proof.
 intros V J I;rewrite selected_address by exact J;unfold table_row.
 pose proof(valid_weight pc pad s pair k j V Pair J) as Range.
 assert (K: In (SA.key_table s j,17*160) (external_ranges s)).
 { unfold external_ranges;apply in_or_app;right;apply in_map_iff;exists j;split;[reflexivity|apply in_seq;lia]. }
 destruct k;cbn [affine SA.columns] in *;unfold table_address,legal_index in *.
 all: first [apply (word_unchanged s u (SA.key_table s j) (17*160));[exact Bytes|exact K|unfold SA.key_table;lia|unfold SA.key_table;lia]|
  apply (word_unchanged s u (regs s 2%nat) (273*120));[exact Bytes|right;left;reflexivity|lia|lia]].
Qed.
End Transfer.

From Machine.core Require Bits State.
From Machine.core.theory Require BlockAccess Permissions Basics.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.packing.BlockPipeline sym.regions.RegionAccess.
From Ed25519Simd.StageRound Require CoreRun.

(* The child computes its read set from the live registers and memory. Every
   selected row is in a table supplied at ladder entry, even after earlier
   rounds have overwritten the staging area. *)
Lemma stage_reads slide s u pair x :
 stage_registers s (pad_of s) pair u -> sources_unchanged s u -> (pair<32)%nat ->
 valid_inputs (slide+stage_pc) (pad_of s) s ->
 SA.Guard.readable (SA.access u (slide+stage_pc) S.image) x=true ->
 SA.Guard.readable (permissions slide s) x=true.
Proof.
 intros G M Pair V Read.
 apply existsb_exists in Read as [[a n] [Member Inside]];apply Permissions.within_spec in Inside.
 assert (Arg:forall r,In r [1;2;4;6;7;8;9]%nat -> regs u r=regs (entry_for (pad_of s) s pair) r) by exact G.
 assert (Outer:forall a n, In (a,n) (external_ranges s) -> a<=x<a+n ->
     SA.Guard.readable (permissions slide s) x=true).
 { intros b m I X;eapply RegionAccess.byte_region;[right;right;exact I|exact X]. }
 destruct Member as [Eq|[Eq|Lane]].
 - injection Eq as <- <-;rewrite (Arg 6%nat ltac:(simpl;tauto)) in Inside.
   eapply Outer;[left;reflexivity|exact Inside].
 - injection Eq as <- <-;rewrite (Arg 4%nat ltac:(simpl;tauto)) in Inside.
   change (base_of s-8<=x<base_of s-8+8) in Inside.
   eapply RegionAccess.byte_region;[left;reflexivity|].
   unfold base_of,staging,pad_of in *;pose proof(Z.mod_pos_bound (regs s 4%nat) 64 ltac:(lia));lia.
 - apply in_flat_map in Lane as [j [J Slot]];apply in_seq in J.
   destruct Slot as [Eq|[Eq|Rows]].
   1,2: injection Eq as <- <-;unfold SA.digit_addr in Inside;
     repeat rewrite Arg in Inside by (cbv [In];tauto).
   + change (regs s 1%nat+64*Z.of_nat j+2*Z.of_nat pair+0<=x<
             regs s 1%nat+64*Z.of_nat j+2*Z.of_nat pair+0+2) in Inside.
     eapply Outer;[do 2 right;left;reflexivity|lia].
   + change (regs s 8%nat+64*Z.of_nat j+2*Z.of_nat pair+0<=x<
             regs s 8%nat+64*Z.of_nat j+2*Z.of_nat pair+0+2) in Inside.
     eapply Outer;[do 3 right;left;reflexivity|lia].
   + apply in_map_iff in Rows as [k [Eq _]];injection Eq as <- <-.
     pose proof (placement_preserved _ _ _ _ G M Pair _ _ (proj2 V pair Pair)) as Layout.
     pose proof (StageRound.Selection.entry_bounds Layout k j ltac:(lia)) as Cover.
     assert (Key:In (SA.key_table u j,17*160) (external_ranges s)).
     { rewrite (key_pointer _ _ _ _ G M Pair j ltac:(lia)).
       apply in_or_app;right;apply in_map_iff;exists j;split;[reflexivity|apply in_seq;lia]. }
     assert (Base:In (regs u 2%nat,273*120) (external_ranges s)).
     { rewrite Arg by (cbv [In];tauto);right;left;reflexivity. }
     change (SA.selected u k j<=x<SA.selected u k j+8*Z.of_nat (SA.columns k)) in Inside.
     destruct k;destruct Cover as [_ [Lo Hi]];
       first [solve [apply (Outer _ _ Key);lia]|solve [apply (Outer _ _ Base);lia]].
Qed.

Lemma stage_call slide s u pair ks c cf pol :
 stage_registers s (pad_of s) pair u -> sources_unchanged s u -> (pair<32)%nat ->
 valid_inputs (slide+stage_pc) (pad_of s) s ->
 well_formed u -> related u cf ks c -> State.rip c=Bits.w64(slide+stage_pc) ->
 Machine.core.theory.Program.loaded c (slide+stage_pc) StageRound.ObjectBytes.symbol_bytes ->
 (forall x,base_of s<=x<base_of s+3520 -> State.writable pol x=true) ->
 let '(back,v):=S.run (slide+stage_pc) u in exists n t,
 SA.Guard.run (permissions slide s) pol n c=Some t /\ State.rip t=back /\ related v None ks t.
Proof.
 intros G M Pair V WF Rel PC Image Loan.
 pose proof (placement_preserved _ _ _ _ G M Pair _ _ (proj2 V pair Pair)) as Layout.
 pose proof (proj1(SA.linked_code _ SO.assembled_stage_round_correct)) as Raw.
 rewrite <-Raw in Image,Layout.
 pose proof (CoreRun.simulate_checked _ _ _ _ _ WF Rel PC Image Layout) as Run.
 destruct (S.run _ _) as [back v];destruct Run as (n & t & Run & End).
 exists n,t;split;[|exact End]. eapply Permissions.run_weaken;[| | |exact Run].
 - intros x H;apply Loan;apply BlockPipeline.allowed in H.
   change (regs u 7%nat<=x<regs u 7%nat+3520) in H;rewrite G in H by (cbv [In];tauto);exact H.
 - intros x H;apply Permissions.within_spec in H;eapply BlockAccess.image_member.
   + right;left;reflexivity.
   + now rewrite <-Raw.
 - intros x;apply (stage_reads slide s u pair x G M Pair V).
Qed.

Lemma entry_inputs slide s u : placement slide s -> StageEntry.entry_state slide s u ->
 stage_registers s (pad_of s) 31 u /\ sources_unchanged s u.
Proof.
 intros P E;destruct(StageEntry.stage_arguments _ _ _ E) as [SP [DI [SI [DX [CX [R8 [Idx _]]]]]]].
 assert (Align:StageEntry.base (regs s 4%nat)=regs s 4%nat+staging(pad_of s))
  by (unfold StageEntry.base,staging,pad_of;ring).
 split.
 - intros r [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try assumption;
   unfold entry_for,set,set_regs;cbn [regs Instructions.put Nat.eqb];rewrite <-Align;assumption.
 - intros a n I x R;rewrite (StageEntry.stage_memory _ _ _ E).
   apply (frame _ _ (StageEntry.stage_stack_stores _ _ _ E)).
   destruct (source_regions _ _ P _ _ I) as [_ Apart];unfold ByteRanges.disjoint in Apart;lia.
Qed.

Theorem checked slide s u : placement slide s -> valid_inputs (slide+stage_pc) (pad_of s) s ->
 StageEntry.entry_state slide s u -> let '(ip,v):=S.run (slide+stage_pc) u in first_stage_result slide s u ip v.
Proof.
 intros P V E;destruct(entry_inputs _ _ _ P E) as [G M].
 pose proof(placement_preserved _ _ _ _ G M ltac:(lia) _ _ (proj2 V 31%nat ltac:(lia))) as Layout.
 pose proof(SA.stage_correct _ SO.component_checks _ _ Layout (StageEntry.stage_words _ _ _ E)) as Post.
 destruct(SA.write_footprint _ SO.component_checks _ _ Layout) as [Safe Log].
 pose proof(SA.returned_words _ SO.component_checks (slide+stage_pc) u (StageEntry.stage_words _ _ _ E)) as Words.
 cbv zeta in Post;destruct(S.run (slide+stage_pc) u) as [ip v] eqn:Run in Post,Log,Words|-*;cbn [snd] in Log.
 destruct Post as [_ [_ [_ [PC [SP [Saved [_ [B Rows]]]]]]]].
 assert (Dst:regs u 7%nat=base_of s) by (apply G;cbv [In];tauto).
 assert (Stack:regs u 4%nat=base_of s-8) by (apply G;cbv [In];tauto).
 constructor.
 - rewrite PC;apply (StageEntry.stage_return_word _ _ _ E).
 - rewrite SP,Stack;ring.
 - exact Saved.
 - rewrite Saved by (simpl;tauto);destruct (StageEntry.stage_arguments _ _ _ E) as [_ [_ [_ [_ [_ [_ [_ [Pt _]]]]]]]];exact Pt.
 - exact Words.
 - intros x;unfold stage_stores;rewrite replay_app,<-(StageEntry.stage_memory _ _ _ E);apply Log.
 - unfold stage_stores;apply Forall_app;split;[apply (StageEntry.stage_stack_stores _ _ _ E)|].
   eapply Forall_impl;[|exact Safe];intros w W x X;specialize(W x X);unfold SA.destination in W.
   rewrite Dst in W;unfold base_of,staging,pad_of in W;pose proof(Z.mod_pos_bound (regs s 4%nat) 64 ltac:(lia));cbv beta;lia.
 - intros k i j I J;rewrite <-Dst,Rows by assumption.
   eapply selected_data;[exact G|exact M|lia|exact V|exact J|exact I].
Qed.

(* Placement at the outer ABI supplies the exact stack and buffer geometry
   of the two top-digit setup segments. *)
From Ed25519Simd.FullLadder Require Import Native.
From Machine Require Import sym.regions.FlatMemory sym.regions.WordBounds.

Lemma entry slide s c : Audit.placement slide s -> well_formed s ->
 MappedFetch.mapped (mem s) (slide+entry_pc) symbol_bytes ->
 exists u k,StageEntry.entered slide s c u k /\ StageEntry.entry_state slide s u.
Proof.
 intros P W M;destruct(loaded_images _ _ P _ _ (or_introl eq_refl)) as [Img [_ Apart]].
   destruct(loaded_images _ _ P _ _ (or_intror (or_introl eq_refl))) as [Stage _].
   pose proof(frame_range _ _ P) as Stack.
   assert (Code:54<Z.of_nat(length symbol_bytes)) by (vm_compute;reflexivity).
   assert (Target:0<Z.of_nat(length Ed25519Simd.StageRound.ObjectBytes.symbol_bytes)) by (vm_compute;reflexivity).
   eapply StageEntry.checked;try eassumption;unfold fits64,word64 in *;lia.
Qed.

Lemma seed slide s v c : Audit.placement slide s -> well_formed v ->
 regs v 3%nat=regs s 7%nat -> regs v 4%nat=base_of s ->
 MappedFetch.mapped (mem v) (slide+entry_pc) symbol_bytes ->
 exists u ws,NativeSeed.run (slide+entry_pc) v c u ws /\ NativeSeed.result (regs s 7%nat) (base_of s) v u ws.
Proof.
 intros P W Pt Stack Map.
   pose proof (point_aligned _ _ _ (child_layout _ _ P)) as PA;pose proof (cache_aligned _ _ _ (child_layout _ _ P)) as CA.
   destruct(ladder_placement _ _ _ (child_layout _ _ P)) as [_ SA SF PF CF PS CS CP Code].
   destruct(loaded_images _ _ P _ _ (or_introl eq_refl)) as [_ [Separate _]].
   eapply NativeSeed.checked;[exact W|exact Pt|exact Stack|exact (conj PA PF)|split;[exact CA|]| |exact Map|].
 - unfold fits64 in *;lia.
 - unfold disjoint in *;lia.
 - intros x X;unfold SeedPath.region,disjoint in *;lia.
Qed.
