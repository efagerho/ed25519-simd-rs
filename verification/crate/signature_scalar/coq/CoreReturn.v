(* The actual return from the linked symbol. The input and comparison block
   passes its live registers directly into the packing block. That block can
   write only the eight output rows. The final three instructions read the
   mask, clear upper lanes and pop the return address. *)
From Coq Require Import ZArith List Bool Lia.
From Machine Require Import sym.regions.WordBounds sym.cursors.LinkedCalls sym.regions.ByteMemory
  sym.regions.MemoryGeometry sym.regions.FlatMemory sym.packing.PackedMemory.
From Machine Require sym.packing.Packed sym.masks.MaskTransfer sym.masks.MaskedWords.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics BitWords Reads Policy BlockWalk.
From Machine.core.theory Require Program.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related sym.masks.MaskSim.
From Machine Require sym.masks.MaskedWordsSim sym.packing.PackedSim.
From Ed25519Simd Require Radix16Output.
From Ed25519Simd.SignatureScalar Require Import Audit Comparison Words.
From Ed25519Simd.SignatureScalar Require Program.
Import ListNotations. Local Open Scope Z_scope.
Module C := Machine.core.theory.Program.
Module S := Ed25519Simd.SignatureScalar.Program.
Module P := Packed.

Definition stores := flat_map P.encode Radix16Output.write_digits.
Definition epilogue := encode (KMOVWrk RAX S.result_mask) ++ encode VZEROUPPER ++ encode RET.

Lemma upper_related s carry ks c next : related s carry ks c ->
 exists u, exec State.open VZEROUPPER next c=Some u /\ pc u=next /\ State.mem u=State.mem c /\
 related (P.execute 8 [P.Upper] s) carry ks u.
Proof.
 intro R;eexists;split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
 destruct R as [G V Z F M K];constructor.
 - intro g;rewrite upper_registers;apply G.
 - intros r j J;change (w64 (Bits.vzeroupper_lane r j 0 (vecs c r j))=
    w64(P.value s (P.qword (if (r<?16)%nat then P.Words (fun i=>if (i<?2)%nat then P.Initial r i else P.Lit 0)
      else P.Words (P.Initial r)) j))).
   destruct (r<?16)%nat;cbn [andb P.qword P.value];[|apply V,J].
   destruct (Nat.ltb_spec j 2);[rewrite (proj2(Nat.leb_gt 2 j) ltac:(lia));apply V,J|
     rewrite (proj2(Nat.leb_le 2 j) ltac:(lia));reflexivity].
 - exact Z.
 - exact F.
 - intro x;rewrite upper_memory;apply M.
 - exact K.
Qed.

Lemma finish rows carry ks c permissions pol a pred : well_formed rows -> related rows carry ks c ->
 (forall j,(j<16)%nat -> kbit c S.result_mask j=pred j) ->
 C.loaded c a epilogue -> fits64 a (Z.of_nat(length epilogue)) -> rip c=w64 a ->
 (forall x,a<=x<a+8 -> Guard.executable permissions x=true) ->
 Guard.span_ok (Guard.readable permissions) (regs rows 4%nat) 8=true ->
 let eax:=S.mask16 pred in let body:=P.execute 8 [P.Upper] (set rows 0 eax) in
 exists t,Guard.run permissions pol 3 c=Some t /\ rip t=w64 (read_word (LinkedCalls.mem body) (regs body 4%nat)) /\
 related (returning body) carry ks t.
Proof.
 intros W R Bits Image [Lo Hi] PC Text RetSlot eax body.
 assert (Mask:bits_value 16 (kbit c S.result_mask)=eax).
 { apply bits_value_ext,Bits. }
 assert (MW:word64 eax) by (pose proof (proj1(MaskTransfer.kmov_value pred));unfold eax,word64;lia).
 change (a+8<=2^64) in Hi.
 set (u:=with_pc (set_reg c RAX eax) (a+4)).
 assert (One:Guard.step permissions pol c=Some u).
 { assert (Here:rip c=a) by (rewrite PC;apply w64_small;lia).
   rewrite (GuardFacts.checked_encoded _ _ _ _ (KMOVWrk RAX S.result_mask) _ eq_refl Image Here).
   2:{ unfold Guard.permitted;rewrite Here;apply andb_true_iff;split;[|reflexivity].
       apply GuardFacts.span_checked;change (length(encode (KMOVWrk RAX S.result_mask))) with 4%nat;split;[lia|split;[lia|intros;apply Text;lia]]. }
   change (Some (with_pc (set_reg c RAX (bits_value 16 (kbit c S.result_mask))) (a+4))=Some u);now rewrite Mask. }
 assert (U:related (set rows 0 eax) carry ks u) by (apply wr_pc,(wr_reg rows carry ks c RAX);[reflexivity|exact R]).
 assert (Suffix:C.loaded u (a+4) (encode VZEROUPPER++encode RET)).
 { exact (C.loaded_suffix c a (encode (KMOVWrk RAX S.result_mask)) _ Image). }
 destruct (upper_related _ _ _ u (a+4+3) U) as [v [Upper [VPC [Mem V]]]].
 assert (Two:Guard.step permissions pol u=Some v).
 { assert (Here:rip u=a+4) by (change (w64(a+4)=a+4);apply w64_small;lia).
   rewrite (GuardFacts.checked_encoded _ _ _ _ VZEROUPPER (encode RET) eq_refl Suffix Here);[exact Upper|].
   unfold Guard.permitted;rewrite Here;apply andb_true_iff;split;[|reflexivity].
   apply GuardFacts.span_checked;change (length(encode VZEROUPPER)) with 3%nat;split;[lia|split;[lia|intros;apply Text;lia]]. }
 assert (Last:C.loaded v (a+4+3) (encode RET)).
 { intros i I;unfold State.byte;rewrite Mem;exact (C.loaded_suffix u (a+4) (encode VZEROUPPER) (encode RET) Suffix i I). }
 assert (WB:well_formed body).
 { apply (PackedSim.execute_words false);[reflexivity|now apply set_wf]. }
 change (related body carry ks v) in V.
 assert (End:Guard.step permissions pol v=exec pol RET (a+4+3+1) v).
 { assert (Here:rip v=a+4+3) by (unfold rip;rewrite VPC;apply w64_small;lia).
   apply (GuardFacts.checked_encoded _ _ _ _ RET [] eq_refl Last Here).
   unfold Guard.permitted;rewrite Here;apply andb_true_iff;split.
   - apply GuardFacts.span_checked;change (length(encode RET)) with 1%nat;split;[lia|split;[lia|intros;apply Text;lia]].
   - cbn [Guard.operand_reads forallb];rewrite (rd_reg _ _ _ _ WB V RSP);change (Guard.span_ok (Guard.readable permissions) (regs rows 4%nat) 8 && true=true)%bool;now rewrite RetSlot. }
 cbn [Guard.run];rewrite One,Two,End;cbn [exec];eexists;split;[reflexivity|].
 split.
 - change (w64(load 8 v (reg v RSP))=w64(read_word (LinkedCalls.mem body) (regs body 4%nat))).
   rewrite (rd_reg _ _ _ _ WB V),(rd_word _ _ _ _ WB V);reflexivity.
 - apply wr_pc. change (related (set body (gn RSP) (w64(regs body 4%nat+8))) carry ks
    (set_reg v RSP (w64(reg v RSP+8)))).
   rewrite (rd_reg _ _ _ _ WB V);apply wr_reg;[reflexivity|exact V].
Qed.

(* Every stage consumes precisely the bytes preceding the next one. *)
Lemma linked pc code ro : S.image pc ro=Some code -> forall slide e c carry ks,
 placement e (slide+pc) (Z.of_nat(length code)) (slide+ro) ->
 well_formed e -> related e carry ks c -> C.loaded c (slide+pc) code -> rip c=w64(slide+pc) ->
 let result:=S.run pc (Z.of_nat(length code)) ro slide e (fun j k=>ks k j) in
 exists n t,Guard.run (access e (slide+pc) code (slide+ro)) (output_policy e) n c=Some t /\ rip t=fst result /\
 related (snd result) carry (fun k j=>MaskedWords.mask (S.lanes pc ro slide e (fun j k=>ks k j) j) k) t.
Proof.
 intros Image slide e c carry ks Place W Rel Map At result.
 destruct (code_fits _ _ _ _ Place) as [Bounds Apart].
 destruct (entry_checked _ _ _ Image slide e carry ks c W Rel Map Place At)
   as [mid [u [Prefix [Mem [PC [Words [U E]]]]]]].
 set (start:=slide+compare_pc pc+Z.of_nat(length mid)).
 set (prep:=S.prepared pc ro slide e (fun j k=>ks k j)) in *.
 set (p:=output_policy e). set (endpc:=start+Z.of_nat(length stores)).
 change (rip u=w64 start) in PC. change (code=S.load_bytes++mid++stores++epilogue) in E.
 assert (Suffix:C.loaded u start (stores++epilogue)).
 { subst code. pose proof (C.loaded_suffix _ _ _ _ (C.loaded_suffix _ _ _ _ Map)) as L.
   replace start with (slide+pc+Z.of_nat(length S.load_bytes)+Z.of_nat(length mid)) by (unfold start,compare_pc;ring).
   intros i I;rewrite Mem;apply L,I. }
 assert (Digits:C.loaded u start stores).
 { intros i I;rewrite Suffix by (rewrite length_app;lia);now rewrite app_nth1. }
 destruct Bounds as [Lo Hi]. rewrite E,!length_app,!Nat2Z.inj_add in Hi,Apart.
 assert (Span:slide+pc<=start /\ endpc+8<=2^64).
 { change (length epilogue) with 8%nat in Hi. unfold endpc,start,compare_pc;lia. }
 assert (Room:fits64 (PackedSim.base prep) (64*Z.of_nat 8)) by exact (out_fits _ _ _ _ Place).
 assert (NoCode:forall x,start<=x<endpc+8 -> PackedSim.outside prep 8 x).
 { unfold PackedSim.outside,disjoint in *. change (PackedSim.base prep) with (regs e 7%nat).
   change (64*Z.of_nat 8) with 512. change (length epilogue) with 8%nat in Apart.
   unfold endpc,start,compare_pc;intros x X K;lia. }
 assert (WP:well_formed prep) by (apply before_pack,W).
 destruct (PackedSim.execute_checked false 8 Radix16Output.write_digits prep u carry (kbit u) p start
   ltac:(vm_compute;reflexivity) Digits ltac:(change (0<=start /\ endpc<=2^64);lia) PC
   ltac:(intros i I;apply NoCode;unfold endpc,stores in *;lia) ltac:(discriminate) Room
   ltac:(intros x X;change ((regs e 7%nat<=?x)&&(x<?regs e 7%nat+512)=true)%bool;
         apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];apply X)
   WP U) as [v [Pack [[ZF [CF K]] [AtV V]]]].
 set (rows:=P.execute 8 Radix16Output.write_digits prep) in *.
 change (rip v=w64 endpc) in AtV.
 pose proof (GuardFacts.run_erases _ _ _ _ _ Pack) as RawPack.
 set (perm:=access e (slide+pc) code (slide+ro)) in *.
 assert (Text:forall x,start<=x<endpc+8 -> Guard.executable perm x=true).
 { intros x X;unfold perm,access;cbn [Guard.executable];unfold GuardFacts.within.
   apply andb_true_iff;split;[apply Z.leb_le;lia|apply Z.ltb_lt].
   rewrite E,!length_app,!Nat2Z.inj_add;change (length epilogue) with 8%nat.
   unfold endpc,start,compare_pc in *;lia. }
 assert (Packed:Guard.run perm p (length Radix16Output.write_digits) u=Some v).
 { eapply GuardFacts.run_weaken_permissions;[| |exact Pack].
   - intros x H;apply Text;unfold PackedSim.permissions in H;cbn [Guard.executable] in H.
     apply andb_true_iff in H as [L H];apply Z.leb_le in L;apply Z.ltb_lt in H.
     unfold endpc,stores;lia.
   - intros x H;change (false=true) in H;discriminate. }
 assert (Tail:C.loaded v endpc epilogue).
 { intros i I;rewrite (run_confined _ _ _ _ RawPack).
   - exact (C.loaded_suffix _ _ _ _ Suffix i I).
   - apply andb_false_iff. change (i<8)%nat in I.
     specialize (NoCode (endpc+Z.of_nat i) ltac:(unfold endpc;lia)).
     change (~(regs e 7%nat<=endpc+Z.of_nat i<regs e 7%nat+512)) in NoCode.
     destruct (Z_lt_ge_dec (endpc+Z.of_nat i) (regs e 7%nat));[left;apply Z.leb_gt|right;apply Z.ltb_ge];lia. }
 set (ms:=fun j=>MaskedWords.mask (S.lanes pc ro slide e (fun j k=>ks k j) j) S.result_mask).
 destruct (finish rows carry (kbit u) v perm p endpc ms
   (PackedSim.execute_words false 8 Radix16Output.write_digits prep ltac:(vm_compute;reflexivity) WP)
   V ltac:(intros j J;rewrite K;exact (MaskedWordsSim.mask_value _ _ Words S.result_mask j ltac:(lia)))
   Tail ltac:(change (0<=endpc /\ endpc+8<=2^64);unfold endpc in *;lia) AtV
   ltac:(intros;apply Text;unfold endpc in *;lia)
   ltac:(change (Guard.span_ok (Guard.readable perm) (regs e 4%nat) 8=true);
     eapply (GuardFacts.span_weaken (GuardFacts.within (regs e 4%nat) 8));
     [intros x OK;unfold perm,access;cbn [Guard.readable];now rewrite OK,Bool.orb_true_r|
      destruct (proj1(ret_fits _ _ _ _ Place));apply GuardFacts.span_within;lia])) as [t [End [IP T]]].
 assert (Body:well_formed (S.body pc ro slide e (fun j k=>ks k j))).
 { apply (PackedSim.execute_words false);[reflexivity|apply set_wf].
   - exact (PackedSim.execute_words false 8 Radix16Output.write_digits prep ltac:(vm_compute;reflexivity) WP).
   - change (word64 (S.mask16 ms)).
     pose proof (proj1(MaskTransfer.kmov_value ms));unfold word64;lia. }
 eexists;exists t;split.
 - eapply GuardFacts.run_append;[|eapply GuardFacts.run_append;[exact Packed|exact End]].
   eapply (GuardFacts.run_weaken perm perm read_only p);[intros x H;discriminate|auto|auto|exact Prefix].
 - split.
   2:{ destruct T as [G Vect FlagZ FlagC MemT Masks];constructor;try assumption.
       intros k j;rewrite Masks;destruct (Nat.ltb_spec j 64) as [J|J];[|reflexivity].
       exact (MaskedWordsSim.mask_value _ _ Words k j J). }
   unfold result,S.run.
   change (rip t=w64(read_word (LinkedCalls.mem (S.body pc ro slide e (fun j k=>ks k j)))
     (w64(regs (S.body pc ro slide e (fun j k=>ks k j)) 4%nat)))).
   rewrite (w64_small _ (proj1 Body 4%nat));exact IP.
Qed.

From Curve25519 Require Scalar.
From Ed25519Simd.SignatureScalar Require Execution Arithmetic.
Theorem functional_related pc code ro literal :
 S.image pc ro=Some code -> length literal=32%nat /\ Execution.literal_word literal 0=Arithmetic.l0 /\
 Execution.literal_word literal 8=Arithmetic.l1 /\ Execution.literal_word literal 24=Arithmetic.l3 ->
 related_return_spec pc code ro literal.
Proof.
 intros Image Constants slide e c carry ks Place W Order R Map PC.
 set (incoming:=fun j k=>ks k j).
 destruct (linked _ _ _ Image slide e c carry ks Place W R Map PC) as [n [t [Run [At T]]]].
 pose proof (Execution.verified_call pc (Z.of_nat(length code)) ro slide literal e incoming
   Constants Place W Order) as [_ Post].
 fold incoming in T,At. destruct (S.run pc (Z.of_nat(length code)) ro slide e incoming) as [ip out] eqn:Result.
 destruct Post as [Ret [Stack [G [Outside [Bytes [Rax Lanes]]]]]]. cbn [fst snd] in At,T.
 assert (Mem:forall x,byte t x=LinkedCalls.mem out x).
 { intro x;rewrite (rel_mem _ _ _ _ T);apply Z.mod_small,Bytes. }
 assert (AX:reg t RAX=regs out 0%nat).
 { rewrite (rel_reg _ _ _ _ T);apply w64_small;change (0<=regs out 0%nat<2^64);lia. }
 exists n,t;split;[exact Run|split;[congruence|split]].
 - rewrite (rel_reg _ _ _ _ T),(rd_reg _ _ _ _ W R).
   change (w64(regs out 4%nat)=regs e 4%nat+8);rewrite Stack;apply w64_small.
   pose proof (next_sp_fits _ _ _ _ Place);pose proof (proj1 W 4%nat);unfold word64 in *;lia.
 - split;[intros g Saved;rewrite (rel_reg _ _ _ _ T),(rel_reg _ _ _ _ R),G by assumption;reflexivity|].
   split;[intros x X;rewrite Mem,(rd_mem _ _ _ _ W R);apply Outside,X|].
   rewrite AX;split;[exact Rax|]. intros j J.
   specialize (Lanes j J). rewrite (rd_reg _ _ _ _ W R).
   replace (map _ (seq 0 64)) with (digits out (regs e 7%nat) j);[exact Lanes|].
   unfold digits;apply map_ext;intro k;now rewrite Mem.
Qed.

(* The public form: the symbolic CPU is the view of the caller's core state,
   which is well formed and related to it by construction. *)
Theorem functional pc code ro literal :
 S.image pc ro=Some code -> length literal=32%nat /\ Execution.literal_word literal 0=Arithmetic.l0 /\
 Execution.literal_word literal 8=Arithmetic.l1 /\ Execution.literal_word literal 24=Arithmetic.l3 ->
 core_return_spec pc code ro literal.
Proof.
 intros Image Constants slide c e Place Order Map PC.
 exact (functional_related pc code ro literal Image Constants slide e c (State.cf c) (State.kmasks c)
   Place (StateView.words c) Order (StateView.represents c) Map PC).
Qed.
