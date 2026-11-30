(* A register/mask block can read qwords at linked literal addresses.
   Each fetch and each literal read is checked on the state that executes it. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Step.
From Machine.core.theory Require Import Basics Program RoundTrip.
From Machine.core.theory Require Access.
From Machine Require sym.masks.MaskedWordsSim.
From Machine Require sym.masks.MaskedWords sym.regions.MemoryGeometry.
Import ListNotations. Local Open Scope Z_scope.
Module W := MaskedWords.
Module Guard := Machine.core.Access.

Definition reads_literal read slide op := match op with
 | W.Compare _ _ _ _ (W.Rip addr)=>Guard.span_ok read (w64(slide+addr)) 8
 | _=>true end.

Lemma operand read slide pc c op : reads_literal read slide op=true ->
 Access.data_allowed read c (slide+(pc+Z.of_nat(length(W.encode pc op)))) (MaskedWordsSim.instruction pc op).
Proof.
 intros Safe;destruct op as [pred d g a [b|target]| | |[] x| | |];try (is_var pred;destruct pred);
 unfold Access.data_allowed;cbn [MaskedWordsSim.instruction W.cmp_instr Guard.operand_reads In];try contradiction.
 all: apply Access.single_span;
   unfold ea,W.encode,W.relative,W.cmp_bytes;rewrite MaskedWordsSim.cmp_len;
   match goal with |- context[w64 ?x] => replace x with (slide+target) by ring end;exact Safe.
Qed.

Local Lemma from_lanes read fetch pol slide ops : forall pc code vs c t,
 W.assemble pc ops=Some code -> Forall (fun op=>reads_literal read slide op=true) ops ->
 loaded c (slide+pc) code -> MemoryGeometry.fits64 (slide+pc) (Z.of_nat(length code)) ->
 (forall j,(j<length code)%nat -> fetch (slide+pc+Z.of_nat j)=true) ->
 MaskedWordsSim.agrees c vs -> rip c=w64(slide+pc) -> Step.run pol (length ops) c=Some t ->
 Guard.run (Guard.Permissions fetch read) pol (length ops) c=Some t.
Proof.
 induction ops as [|op ops IH];intros pc code vs c t Asm Safe Map [Lo Hi] Text A PC Raw;[exact Raw|].
 cbn [W.assemble assemble_at] in Asm;destruct (W.valid pc op) eqn:Valid;[|discriminate].
 set (bs:=W.encode pc op) in *;set (after:=pc+Z.of_nat(length bs)) in *.
 destruct (W.assemble after ops) as [tail|] eqn:Rest;[|discriminate];injection Asm as <-.
 apply Forall_cons_iff in Safe as [Head More]. rewrite length_app,Nat2Z.inj_add in Hi.
 pose proof (MaskedWordsSim.encodable _ _ Valid) as V.
 assert (E:encode(MaskedWordsSim.instruction pc op)=bs) by (symmetry;apply MaskedWordsSim.encoding).
 pose proof (proj1 (encode_length _ V)) as Nonempty;rewrite E in Nonempty.
 assert (At:rip c=slide+pc) by (rewrite PC;apply w64_small;lia).
 assert (Image:loaded c (slide+pc) (encode(MaskedWordsSim.instruction pc op)++tail)) by (now rewrite E).
 assert (Permit:Guard.permitted (Guard.Permissions fetch read) c (length(encode(MaskedWordsSim.instruction pc op))) (MaskedWordsSim.instruction pc op)=true).
 { unfold Guard.permitted;rewrite E,At;apply andb_true_iff;split.
   - apply Access.span_checked;split;[exact Lo|split;[lia|intros j J;apply Text;rewrite length_app;lia]].
   - apply forallb_forall;intros [x n] Member. rewrite <-Z.add_assoc in Member;exact (operand _ _ _ _ _ Head _ _ Member). }
 destruct (MaskedWordsSim.operation slide pc op pol c vs Valid A) as (u & Exec & Next & [Mem _] & U).
 change (exec pol (MaskedWordsSim.instruction pc op) (slide+(pc+Z.of_nat(length bs))) c=Some u) in Exec.
 cbn [length Step.run] in Raw;rewrite (step_encoded pol c _ _ _ V Image At),E,<-Z.add_assoc,Exec in Raw.
 cbn [length Guard.run];rewrite (Access.checked_encoded _ _ _ _ _ _ V Image At Permit),E,<-Z.add_assoc,Exec.
 eapply (IH after tail _ u t Rest More);[|split;unfold after;lia| |exact U| |exact Raw].
 - intros j J;unfold byte;rewrite Mem. unfold after;rewrite Z.add_assoc;apply (loaded_suffix _ _ _ _ Map j J).
 - intros j J;unfold after;rewrite !Z.add_assoc,<-Z.add_assoc,<-Nat2Z.inj_add;apply Text;rewrite length_app;lia.
 - unfold rip;now rewrite Next.
Qed.

Theorem check_run read fetch pol slide ops pc code c t :
 W.assemble pc ops=Some code -> Forall (fun op=>reads_literal read slide op=true) ops ->
 loaded c (slide+pc) code -> MemoryGeometry.fits64 (slide+pc) (Z.of_nat(length code)) ->
 (forall j,(j<length code)%nat -> fetch (slide+pc+Z.of_nat j)=true) ->
 rip c=w64(slide+pc) -> Step.run pol (length ops) c=Some t ->
 Guard.run (Guard.Permissions fetch read) pol (length ops) c=Some t.
Proof.
 intros. eapply (from_lanes _ _ _ _ _ _ _ (fun j=>W.Lane (fun r=>lane c r j) (fun k=>kbit c k j) (reg c RAX)));try eassumption.
 constructor;reflexivity.
Qed.
