(* The three transpose phases use the same output region. Follow each load
   and shuffle from its linked bytes, with the previous phase's updated memory. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.MemoryGeometry sym.regions.WordBounds
 sym.packing.IndexedRegisterWords.
From Machine Require sym.assembly.IndexedLoad sym.packing.IndexedLoads sym.packing.Packed.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Reads Program Policy BlockWalk.
From Machine Require Import sym.cursors.Related sym.cursors.Correspond.
From Machine Require sym.packing.IndexedSim sym.packing.PackedSim sym.regions.RegionABI.
From Ed25519Simd.StageRound Require Import Program Audit Selection Execution.
From Ed25519Simd.StageRound Require Reads.
Import ListNotations. Local Open Scope Z_scope.
Module C := Machine.core.theory.Program.
Module S := Ed25519Simd.StageRound.Program.
From Machine Require Import sym.packing.BlockPipeline.
From Machine Require sym.cursors.StateView.
Module X := IndexedLoads.
Module P := Packed.

Definition stages := [Index prefix] ++ flat_map (fun k=>[Index (load_block k);Pack (route k)]) operands ++ [Pack [P.Upper]].
Lemma stages_checked : Forall (fun b=>checked true 55 b=true /\ preserves_output 55 b) stages.
Proof. repeat constructor;vm_compute;reflexivity. Qed.

From Machine Require Import sym.cursors.WordSemantics sym.regions.FlatMemory sym.regions.ByteMemory.
Lemma image_stages : image=flat_map block_bytes stages++encode RET.
Proof. vm_compute;reflexivity. Qed.

Lemma stages_readable e pc : Audit.placement pc (Z.of_nat(length S.image)) e -> byte_memory (LinkedCalls.mem e) ->
 BlockPipeline.reads 55 (Guard.readable (Audit.access e pc S.image)) e stages.
Proof.
 intros Place B;destruct (stage_returns Place B) as [OddReads [BaseReads [EvenReads _]]].
 cbn [stages operands flat_map app BlockPipeline.reads BlockPipeline.apply_block].
 repeat split;try (intros x H;change (false=true) in H;discriminate);
   try (intros expr n H;change False in H;contradiction);
   eapply (Reads.indexed Place);eassumption.
Qed.

Local Opaque P.execute X.execute.

(* A caller may already have an exact register and lane correspondence. Keep
   it across the staging return so the same proof can run at every digit pair. *)
Theorem simulate_checked e pc ks c carry :
 well_formed e -> related e carry ks c -> rip c=w64 pc -> C.loaded c pc S.image ->
Audit.placement pc (Z.of_nat(length S.image)) e ->
 let '(back,out):=S.run pc e in exists n t,Guard.run (Audit.access e pc S.image) (BlockPipeline.policy 55 e) n c=Some t /\
 rip t=back /\ related out None ks t.
Proof.
 intros W Rel IP Loaded Place.
 set (ops:=flat_map block_bytes stages).
 set (st:=P.execute 55 [P.Upper] (S.body e)).
 assert (R:related e None ks c) by (destruct Rel;constructor;auto;exact I).
 assert (Win:window 55 e pc (ops++encode RET) c).
 { unfold ops;rewrite <-image_stages;destruct (code_range _ _ _ Place) as [Fit Sep].
   constructor;[exact IP|exact Loaded|exact Fit|].
   intros i I D;change (regs e 7%nat<=pc+Z.of_nat i<regs e 7%nat+3520) in D;change (disjoint (regs e 7%nat) 3520 pc (Z.of_nat(length S.image))) in Sep;apply Nat2Z.inj_lt in I;unfold disjoint in Sep;lia. }
 destruct (sequence 55 e true (fun _=>output_aligned _ _ _ Place) (output_range _ _ _ Place)
   stages stages_checked pc (encode RET) e c ks Win eq_refl W R)
   as (n & back & _ & Guarded & End & WB & RB).
 set (perm:=Audit.access e pc S.image).
 assert (Text:forall x,pc<=x<pc+Z.of_nat(length S.image) -> Guard.executable perm x=true).
 { intros x X;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia. }
 assert (Steps:Guard.run perm (BlockPipeline.policy 55 e) n c=Some back).
 { apply Guarded;[|exact (stages_readable e pc Place (proj2(proj2 W)))].
   intros i I;apply Text;rewrite image_stages,length_app;lia. }
 change (well_formed st) in WB;change (related st None ks back) in RB.
 set (a:=pc+Z.of_nat(length ops)).
 change (window 55 e a (encode RET) back) in End;destruct End as [At Map [Lo Hi] _].
 assert (IPback:rip back=a) by (rewrite At;apply w64_small;change (a+1<=2^64) in Hi;lia).
 assert (Last:Guard.step perm (BlockPipeline.policy 55 e) back=exec (BlockPipeline.policy 55 e) RET (a+1) back).
 { apply (GuardFacts.checked_encoded _ _ _ a RET [] eq_refl Map IPback).
   unfold Guard.permitted;rewrite IPback;apply Bool.andb_true_iff;split.
   - apply GuardFacts.span_checked;change (length(encode RET)) with 1%nat.
     split;[exact Lo|split;[exact Hi|intros j J;apply Text;rewrite image_stages,length_app,Nat2Z.inj_add;
       change (Z.of_nat(length(encode RET))) with 1;unfold a,ops;lia]].
   - cbn [Guard.operand_reads forallb];rewrite (rd_reg _ _ _ _ WB RB RSP).
     assert (SP:regs st 4%nat=regs e 4%nat) by (exact (Execution.stack_before Place)).
     change (Guard.span_ok (Guard.readable perm) (regs st 4%nat) 8 && true=true)%bool;rewrite SP,Bool.andb_true_r.
     eapply Reads.region with (base:=regs e 4%nat) (size:=8);[cbn [sources In app];tauto|exact (return_range _ _ _ Place)|unfold within;lia]. }
 set (final:=with_pc (set_reg back RSP (w64(reg back RSP+8))) (load 8 back (reg back RSP))).
 assert (Run:Guard.run perm (BlockPipeline.policy 55 e) 1 back=Some final) by (cbn [Guard.run];rewrite Last;reflexivity).
 assert (RF:related (returning st) None ks final).
 { unfold final;apply wr_pc. change (related (set st (gn RSP) (w64(regs st 4%nat+8))) None ks
     (set_reg back RSP (w64(reg back RSP+8)))).
   rewrite (rd_reg _ _ _ _ WB RB);apply wr_reg;[reflexivity|exact RB]. }
 exists (n+1)%nat,final;split;[eapply GuardFacts.run_append;eassumption|split;[|exact RF]].
 unfold final;rewrite rip_with_pc,(rd_reg _ _ _ _ WB RB),(rd_word _ _ _ _ WB RB).
 change (w64(read_word (LinkedCalls.mem st) (regs st 4%nat))=
     word(read_word (LinkedCalls.mem st) (word(regs st 4%nat)))).
 now rewrite (word_fits _ (proj1 WB _)).
Qed.

Corollary simulate e pc ks c carry :
 well_formed e -> related e carry ks c -> rip c=w64 pc -> C.loaded c pc S.image ->
 Audit.placement pc (Z.of_nat(length S.image)) e ->
 let '(back,out):=S.run pc e in exists n t,Step.run (BlockPipeline.policy 55 e) n c=Some t /\
 rip t=back /\ related out None ks t.
Proof.
 intros W R At Image Place;pose proof (simulate_checked _ _ _ _ _ W R At Image Place) as Call.
 destruct (S.run pc e) as [back out]. destruct Call as (n & t & Steps & Post).
 exists n,t;split;[eapply GuardFacts.run_erases;exact Steps|exact Post].
Qed.

Theorem native_return : Audit.native S.image.
Proof.
 intros c e pc Loaded Place.
 pose proof(StateView.words c) as W;change (well_formed e) in W.
 pose proof(simulate_checked e pc _ c _ W (StateView.represents c) (eq_sym(w64_idem _)) Loaded Place) as Call.
 pose proof(stage_words pc e W) as WF.
 pose proof(stage_returns Place (proj2(proj2 W))) as Post.
 destruct(S.run pc e) as [back out] in Call,WF,Post;cbn [snd] in WF.
 destruct Call as (n & t & Run & IP & R).
 destruct Post as [_ [_ [_ [Back [SP [Saved [_ [_ Rows]]]]]]]].
 exists n,t;split;[exact Run|split].
 - unfold SysV.returns_to;rewrite IP,Back;split;[apply RegionABI.reads_any|split].
   + rewrite (rd_reg _ _ _ _ WF R);change (regs out 4%nat=w64(regs e 4%nat+8)).
     rewrite <-SP;apply eq_sym,w64_small,(proj1 WF).
   + intros g G;rewrite (rd_reg _ _ _ _ WF R),Saved by exact G;apply RegionABI.reg_at.
 - intros k i j I J;rewrite (rd_word _ _ _ _ WF R).
   etransitivity;[apply (Rows k i j I J)|apply RegionABI.reads_any].
Qed.
