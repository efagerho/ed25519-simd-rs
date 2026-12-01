(* A register/mask block can read qwords at linked literal addresses.
   Each fetch and each literal read is checked on the state that executes it. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Program RoundTrip.
From Machine.core.theory Require Permissions.
From Machine Require sym.masks.MaskedWordsSim.
From Machine Require sym.masks.MaskedWords sym.regions.MemoryGeometry.
Import ListNotations. Local Open Scope Z_scope.
Module W := MaskedWords.
Module Guard := Machine.core.Access.

(* Every qword the listing reads is readable where it is mapped. *)
Definition literals_readable read slide pc ops :=
 Forall (fun a=>Guard.span_ok read (w64(slide+a)) 8=true) (W.targets pc ops).

Lemma operand read slide next c i : W.valid i=true ->
 Forall (fun a=>Guard.span_ok read (w64(slide+a)) 8=true) (W.target next i) ->
 Permissions.data_allowed read c (slide+next) i.
Proof.
 intros Valid Safe;destruct (W.valid_source i next Valid) as (f & Src & <-).
 destruct Src as [[] d g a [b|target]| | |[] x| | |];
 unfold Permissions.data_allowed;cbn [W.Compare W.cmp_instr W.Union W.Xor W.MoveImm W.Splat W.Add W.Blend Guard.operand_reads In];try contradiction.
 all: apply Permissions.single_span;apply Forall_inv in Safe;rewrite W.resolved in Safe;
   unfold ea;replace (slide+next+(-next+target)) with (slide+target) by ring;exact Safe.
Qed.

Local Lemma from_lanes read fetch pol slide ops : forall pc code vs c t,
 W.assemble ops=Some code -> literals_readable read slide pc ops ->
 loaded c (slide+pc) code -> MemoryGeometry.fits64 (slide+pc) (Z.of_nat(length code)) ->
 (forall j,(j<length code)%nat -> fetch (slide+pc+Z.of_nat j)=true) ->
 MaskedWordsSim.agrees c vs -> rip c=w64(slide+pc) -> Step.run pol (length ops) c=Some t ->
 Guard.run (Guard.Permissions fetch read) pol (length ops) c=Some t.
Proof.
 induction ops as [|i ops IH];intros pc code vs c t Asm Safe Map [Lo Hi] Text A PC Raw;[exact Raw|].
 destruct (W.assemble_cons _ _ _ Asm) as (Valid & tail & Rest & ->).
 set (after:=pc+W.size i) in *.
 unfold literals_readable in Safe;cbn [W.targets] in Safe;fold after in Safe.
 apply Forall_app in Safe as [Head More]. rewrite length_app,Nat2Z.inj_add in Hi.
 pose proof (W.valid_core _ Valid) as V.
 pose proof (proj1 (encode_length _ V)) as Nonempty.
 assert (At:rip c=slide+pc) by (rewrite PC;apply w64_small;lia).
 assert (Permit:Guard.permitted (Guard.Permissions fetch read) c (length(encode i)) i=true).
 { unfold Guard.permitted;rewrite At;apply andb_true_iff;split.
   - apply Permissions.span_checked;split;[exact Lo|split;[lia|intros j J;apply Text;rewrite length_app;lia]].
   - apply forallb_forall;intros [x n] Member. rewrite <-Z.add_assoc in Member;exact (operand _ _ _ _ _ Valid Head _ _ Member). }
 destruct (MaskedWordsSim.operation slide after i pol c vs (load 8 c) Valid (fun _=>eq_refl) A) as (u & Exec & Next & [Mem _] & U).
 cbn [length Step.run] in Raw;rewrite (step_encoded pol c _ _ _ V Map At),<-Z.add_assoc in Raw;
   change (pc+Z.of_nat(length(encode i))) with after in Raw;rewrite Exec in Raw.
 cbn [length Guard.run];rewrite (Permissions.checked_encoded _ _ _ _ _ _ V Map At Permit),<-Z.add_assoc;
   change (pc+Z.of_nat(length(encode i))) with after;rewrite Exec.
 eapply (IH after tail _ u t Rest More);[|split;unfold after,W.size;lia| |exact U| |exact Raw].
 - intros j J;rewrite Mem. unfold after,W.size;rewrite Z.add_assoc;apply (loaded_suffix _ _ _ _ Map j J).
 - intros j J;unfold after,W.size;rewrite !Z.add_assoc,<-Z.add_assoc,<-Nat2Z.inj_add;apply Text;rewrite length_app;lia.
 - exact Next.
Qed.

Theorem check_run read fetch pol slide ops pc code c t :
 W.assemble ops=Some code -> literals_readable read slide pc ops ->
 loaded c (slide+pc) code -> MemoryGeometry.fits64 (slide+pc) (Z.of_nat(length code)) ->
 (forall j,(j<length code)%nat -> fetch (slide+pc+Z.of_nat j)=true) ->
 rip c=w64(slide+pc) -> Step.run pol (length ops) c=Some t ->
 Guard.run (Guard.Permissions fetch read) pol (length ops) c=Some t.
Proof.
 intros. eapply (from_lanes _ _ _ _ _ _ _ (fun j=>W.Lane (fun r=>lane c r j) (fun k=>kbit c k j) (reg c RAX)));try eassumption.
 constructor;reflexivity.
Qed.

(* The block's execution and its permission check in one statement. *)
Theorem execute_checked read fetch pol slide pc ops code s carry ks c :
 W.assemble ops=Some code -> literals_readable read slide pc ops ->
 loaded c (slide+pc) code -> MemoryGeometry.fits64 (slide+pc) (Z.of_nat(length code)) ->
 (forall j,(j<length code)%nat -> fetch (slide+pc+Z.of_nat j)=true) -> rip c=w64(slide+pc) ->
 LinkedCalls.well_formed s -> Related.related s carry ks c ->
 exists t,Guard.run (Guard.Permissions fetch read) pol (length ops) c=Some t /\
   MaskedWordsSim.registers_only c t /\ rip t=w64(slide+pc+Z.of_nat(length code)) /\
   MaskedWordsSim.agrees t (W.execute pc ops slide s (fun j r=>ks r j)).
Proof.
 intros Asm Literals Map Fit Fetch PC WF R.
 destruct (MaskedWordsSim.execute_sim slide pc ops code s carry ks c pol Asm Map Fit PC WF R) as (t & Run & Kept & End & Final).
 exists t;split;[exact (check_run read fetch pol slide ops pc code c t Asm Literals Map Fit Fetch PC Run)|auto].
Qed.
