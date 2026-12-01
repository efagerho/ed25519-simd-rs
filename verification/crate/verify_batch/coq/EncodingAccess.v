(* The common prepare wrapper reads two pointer cells and copies two
   32-byte encodings per lane. Short windows may repeat the last pointers. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.ScalarBytes sym.cursors.MappedFetch
 sym.cursors.InstructionRoute sym.regions.MemoryGeometry.
From Machine.core Require Import State.
From Machine.core Require Bits Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Reads Policy.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.FetchAccess sym.regions.RegionAccess.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require PrepareCopies.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation text:=CommonBytes.symbol_bytes.

Definition ranges table (ptr:nat->bool->Z) :=
 (table,128)::flat_map (fun j=>[(ptr j false,32);(ptr j true,32)]) (seq 0 8).
Definition permissions bias table ptr := G.Permissions
 (Permissions.within (bias+PrepareCopies.common) (Z.of_nat(length text)))
 (RegionAccess.in_regions (ranges table ptr)).

Section Wrapper.
Variables (bias table:Z) (ptr:nat->bool->Z) (writes:policy) (allowed:Z->Prop).
Local Notation perm:=(permissions bias table ptr).
Local Notation origin:=(bias+PrepareCopies.common).
Hypotheses (permits:forall x,allowed x <-> writable writes x=true)
 (fit:fits64 origin (Z.of_nat(length text)))
 (ro:forall x,origin<=x<origin+Z.of_nat(length text) -> ~allowed x)
 (table_fit:fits64 table 128)
 (source_fit:forall j sig,(j<8)%nat -> fits64 (ptr j sig) 32).

Local Lemma row j : (j<8)%nat ->
 BlockAccess.operands perm writes origin text 78 10 (fun c=>
   let addr:=table+8*Z.of_nat j in reg c R15=addr /\
   load 8 c addr=ptr j false /\ load 8 c (addr+64)=ptr j true).
Proof.
 intro J;set (a:=table+8*Z.of_nat j).
 destruct table_fit as [TL TH];assert (A:table<=a /\ a+72<=table+128) by (unfold a;lia).
 assert (Slot:forall x,table<=x -> x+8<=table+128 -> G.span_ok (G.readable perm) x 8=true).
 { intros;eapply RegionAccess.span_region with (base:=table) (size:=128);[now left|lia|lia|lia|exact H0]. }
 assert (Src:forall sig,G.span_ok (G.readable perm) (ptr j sig) 32=true).
 { intro sig;destruct (source_fit j sig J) as [Lo Hi].
   eapply RegionAccess.span_region with (base:=ptr j sig) (size:=32);[|lia|exact Hi|lia|lia].
   right;apply in_flat_map;exists j;split;[apply in_seq;lia|destruct sig;cbn;tauto]. }
 assert (Word:forall sig,Bits.w64 (ptr j sig)=ptr j sig) by
   (intro sig;destruct(source_fit j sig J);apply Basics.w64_small;lia).
 BlockAccess.decode_operands;intros c (Row & Key & Sig);fold a in Row,Key,Sig.
 assert (EA:forall d,0<=d<=64 -> Bits.w64(reg c R15+0+d)=a+d)
   by (intros d D;rewrite Row,Basics.w64_small by lia;ring).
 split.
 - unfold Permissions.data_allowed;apply Permissions.single_span;unfold Step.ea;
   cbn [Instr.tuple Step.disp_value];rewrite EA by lia;apply Slot;lia.
 - intros u First.
   assert (UD:reg u RDI=ptr j false).
   { apply Policy.some_inj in First;subst u;rewrite Reads.reg_with_pc,Reads.reg_set_reg_same.
     unfold Step.ea;cbn [Instr.tuple Step.disp_value];rewrite EA by lia;now rewrite Z.add_0_r,Key,Word. }
   assert (UR:reg u R15=reg c R15) by (apply Policy.some_inj in First;subst u;reflexivity).
   split.
   + unfold Permissions.data_allowed;apply Permissions.single_span;unfold Step.ea;
     cbn [Instr.tuple Step.disp_value];rewrite UR,EA by lia;apply Slot;lia.
   + intros v Second.
     assert (DI:reg v RDI=ptr j false) by (apply Policy.some_inj in Second;subst v;exact UD).
     assert (SI:reg v RSI=ptr j true).
     { apply Policy.some_inj in Second;subst v;rewrite Reads.reg_with_pc,Reads.reg_set_reg_same.
       unfold Step.ea;cbn [Instr.tuple Step.disp_value];rewrite UR,EA by lia.
       apply Policy.some_inj in First;subst u;rewrite Reads.load_with_pc,Reads.load_set_reg,Z.mul_1_r,Sig,Word;reflexivity. }
     split.
     * unfold Permissions.data_allowed;apply Permissions.single_span;unfold Step.ea;cbn [Instr.tuple Step.disp_value].
       rewrite DI,!Z.add_0_r,Word;apply Src.
     * intros w Move;apply Policy.some_inj in Move;subst w;split.
       -- unfold Permissions.data_allowed;apply Permissions.single_span;unfold Step.ea;cbn [Instr.tuple Step.disp_value].
          rewrite Reads.reg_with_pc,Reads.reg_set_vec,SI,!Z.add_0_r,Word;apply Src.
       -- intros;apply BlockAccess.without_reads;repeat constructor.
Qed.
Local Notation checked:= (FetchAccess.checked perm writes allowed origin text).
Local Lemma block off n st cf pre :
 BlockAccess.operands perm writes origin text off n pre ->
 (forall ks c,well_formed st -> related st cf ks c -> pre c) ->
 checked n (ScalarBytes.State (Running off) st cf).
Proof.
 intros Ops Pre;eapply FetchAccess.checked_block;[exact permits|exact fit|exact ro| |exact Ops|exact Pre].
 intros k K;apply Permissions.within_spec;lia.
Qed.
Local Ltac no_reads := eapply block with (pre:=fun _=>True);
 [BlockAccess.decode_operands;intros;apply BlockAccess.without_reads;repeat constructor|intros;exact I].

Local Lemma rows fuel : forall st, PrepareCopies.row_reads bias table ptr fuel st ->
 checked (10*fuel+4) st.
Proof.
 induction fuel as [|fuel IH];intros [pc s cf] Route.
 - cbn [PrepareCopies.row_reads loc] in Route;subst pc;no_reads.
 - destruct Route as [PC (j & J & RowAddress & View & Next)];cbn [loc] in PC;subst pc.
   replace (10*S fuel+4)%nat with (10+(10*fuel+4))%nat by lia.
   apply FetchAccess.checked_append;[exact ro| |intros mid ws Step;exact (IH _ (Next _ _ Step))].
   eapply block;[exact (row j J)|].
   intros ks c W R;split;[exact (eq_trans (rd_reg _ _ _ _ W R R15) RowAddress)|].
   rewrite !(rd_word _ _ _ _ W R).
   split.
   + pose proof (View j false J) as Key;cbn [cpu_state] in Key;now rewrite Z.add_0_r in Key.
   + replace (table+8*Z.of_nat j+64) with (table+64+8*Z.of_nat j) by ring;exact (View j true J).
Qed.

Theorem through_call s cf : regs s 0%nat mod 2^32<>0 -> PrepareCopies.copy_route bias table ptr s cf ->
 checked 88 (ScalarBytes.State (Running 65) s cf).
Proof.
 intros Live Route;change (checked (4+(10*8+4)) (ScalarBytes.State (Running 65) s cf)).
 apply FetchAccess.checked_append;[exact ro| |intros mid ws Start;exact (rows 8 _ (Route _ _ Start))].
 change (checked (2+2) (ScalarBytes.State (Running 65) s cf)).
 apply FetchAccess.checked_append;[exact ro|no_reads|].
 intros mid ws Guard.
 pose proof (test_zero_branch origin text 65 2 6 false 187 0 s cf ltac:(lia) ltac:(certify_linked)) as Test.
 apply Z.eqb_neq in Live;cbv zeta in Test;rewrite Live in Test.
 change (65+Z.of_nat 2+Z.of_nat 6) with 73 in Test.
 rewrite Test in Guard;injection Guard as <- <-;no_reads.
Qed.
End Wrapper.
