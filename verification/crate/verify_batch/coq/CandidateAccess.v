(* Read permissions of the scorer's double-scalar candidate, fixed before
   its first PUSH. All mutable inputs are in the batch stack and scratch.
   The two immutable tables are the Rust entry arguments. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.LinkedRun sym.regions.ByteMemory.
From Machine.core Require Bits State.
From Machine.core.theory Require Permissions BlockAccess BlockWalk.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.routes Require FramePointer.
From Ed25519Simd.FullLadder Require Audit.
From Ed25519Simd.VerifyBatch Require Import Return LoadedImage BatchScalar.
From Ed25519Simd.VerifyBatch Require LadderTables ReducedDigest LinkedCore.
Import ListNotations. Local Open Scope Z_scope.
Module F:=FullLadder.Audit.
Module G:=Machine.core.Access.
Local Notation candidate:=ScoreStart.candidate.
Local Notation code:=ScoreStart.candidate_code.
Definition texts pol:= [(candidate pol,code pol);
 (Radix16.LinkedBytes.wrapper_pc,Radix16.LinkedBytes.symbol_bytes);
 (Radix16.LinkedBytes.reducer_pc,Scalar.ObjectBytes.symbol_bytes)] ++ F.texts.
Definition data e := [(sp e-16384,16384);(scratch e,25344);(regs e 9%nat,273*120);(regs e 8%nat,17*160)].
Definition permissions pol bias e:=G.Permissions (BlockAccess.image_byte bias (texts pol)) (RegionAccess.in_regions (data e)).
Local Lemma stack e x : sp e-16384<=x<sp e -> RegionAccess.in_regions (data e) x=true.
Proof. intro H;eapply RegionAccess.byte_region;[left;reflexivity|lia]. Qed.
Local Lemma scratch_byte e x : scratch e<=x<scratch e+25344 -> RegionAccess.in_regions (data e) x=true.
Proof. intro H;eapply RegionAccess.byte_region;[right;left;reflexivity|lia]. Qed.
Local Lemma affine e x : regs e 9%nat<=x<regs e 9%nat+273*120 -> RegionAccess.in_regions (data e) x=true.
Proof. intro H;eapply RegionAccess.byte_region;[do 2 right;left;reflexivity|exact H]. Qed.
Local Lemma identity e x : regs e 8%nat<=x<regs e 8%nat+17*160 -> RegionAccess.in_regions (data e) x=true.
Proof. intro H;eapply RegionAccess.byte_region;[do 3 right;left;reflexivity|exact H]. Qed.

Lemma product_fetch pol bias e l x :
 G.executable (F.permissions bias l) x=true -> G.executable (permissions pol bias e) x=true.
Proof.
 intro H;change (BlockAccess.image_byte bias (texts pol) x=true);unfold texts,BlockAccess.image_byte;
 rewrite existsb_app;apply orb_true_iff;now right.
Qed.
Lemma product_read {window:BatchWindow.t} pol bias e before l : LadderEntry.entry pol bias e before l ->
 forall x,G.readable (F.permissions bias (machine l)) x=true -> G.readable (permissions pol bias e) x=true.
Proof.
 intros L x Read;apply existsb_exists in Read as [[a n] [Member X]];apply Permissions.within_spec in X.
 destruct (LadderEntry.arguments _ _ _ _ _ L) as [SP [Pt [Ptr [Base [Sg [K _]]]]]].
 change (RegionAccess.in_regions (data e) x=true).
 pose proof (Z.mod_pos_bound (ScoreFrame.top e-48) 64 ltac:(lia)) as Pad.
 destruct Member as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|Keys]]]]]];try (injection Eq as <- <-).
 - apply stack;rewrite SP in X;unfold CandidateDigest.dst,CandidateDigest.top,ScoreFrame.buffer,FramePointer.bottom,
     ScoreFrame.top,Rows.frame,sp in *;lia.
 - apply stack;rewrite Pt in X;unfold ScoreFrame.buffer,FramePointer.bottom,ScoreFrame.top,Rows.frame,sp in *;lia.
 - apply stack;rewrite Ptr in X;unfold Rows.frame,sp in *;lia.
 - apply affine;now rewrite <-Base.
 - apply scratch_byte;rewrite Sg in X;lia.
 - apply stack;rewrite K in X;unfold CandidateDigest.dst,CandidateDigest.top,ScoreFrame.buffer,FramePointer.bottom,
     ScoreFrame.top,Rows.frame,sp in *;lia.
 - apply in_map_iff in Keys as [j [Eq J]];injection Eq as <- <-;apply in_seq in J.
   destruct (LadderTables.key_pointer _ _ _ _ _ j L ltac:(lia)) as [Id|Local].
   + apply identity;now rewrite Id in X.
   + rewrite Local in X;apply scratch_byte;unfold PrepareChunk.Caller.table_offset,PrepareChunk.Caller.tables_offset,
       PrepareChunk.Caller.table_stride in X;lia.
Qed.

Lemma digest_read pol bias e c : Return.placement e ->
 State.reg c State.RSP=CandidateDigest.dst e-8 -> State.reg c State.RDI=CandidateDigest.dst e ->
 State.reg c State.RSI=Rows.frame e -> forall pc bs target child x,
 G.readable (Radix16.Audit.permissions c pc bs target child) x=true ->
 G.readable (permissions pol bias e) x=true.
Proof.
 intros Place SP DI SI pc bs addr child x Read;apply existsb_exists in Read as [[a n] [Member X]];apply Permissions.within_spec in X.
 destruct (ReducedDigest.frame _ Place) as [Lo [Gap [Hi _]]].
 destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-;apply stack;rewrite ?SP,?DI,?SI in X;unfold Rows.frame,sp in *;lia.
Qed.
Lemma digest_fetch pol bias c e x : G.executable (Radix16.Audit.permissions c
 (bias+Radix16.LinkedBytes.wrapper_pc) Radix16.LinkedBytes.symbol_bytes
 (bias+Radix16.LinkedBytes.reducer_pc) Scalar.ObjectBytes.symbol_bytes) x=true ->
 G.executable (permissions pol bias e) x=true.
Proof.
 intro H;apply existsb_exists in H as [[a n] [Member X]];apply Permissions.within_spec in X.
 destruct Member as [Eq|[Eq|[]]];injection Eq as <- <-;eapply BlockAccess.image_member;
 [right;left;reflexivity|exact X|do 2 right;left;reflexivity|exact X].
Qed.

Section Glue.
Variables (pol:Equations.policy) (bias:Z) (e:cpu).
Hypothesis site:LoadedImage.environment pol bias e.
Local Notation origin:=(bias+candidate pol).
Local Notation perm:=(permissions pol bias e).
Local Notation writes:=(Return.store_policy e).
Definition operands:=BlockAccess.operands perm writes origin (code pol).
Lemma guard off n pre p ks c t : operands off n pre -> CursorProgram.at_cursor e (Return.writable e) p ks c ->
 ip p=origin+off -> pre c -> Step.run writes n c=Some t -> G.run perm writes n c=Some t.
Proof.
 apply (LinkedCore.checked_block _ _ _ site);[apply ScoreStart.candidate_image|].
 intros j J;eapply BlockAccess.image_member;[left;reflexivity|lia].
Qed.
End Glue.

From Machine.core Require Import Instr Step.
From Machine.core.theory Require Reads Basics Policy.
Lemma stack_span pol bias e a n : Return.placement e ->
 sp e-16384<=a -> a+Z.of_nat n<=sp e ->
 G.span_ok (G.readable (permissions pol bias e)) a n=true.
Proof.
 intros Place Lo Hi;destruct (Return.stack_ok _ Place) as [[Start End] _].
 eapply RegionAccess.span_region;[left;reflexivity| | | |];lia.
Qed.
Local Ltac registers :=
 repeat first [rewrite Reads.reg_with_pc | rewrite Reads.reg_set_flags | rewrite Reads.reg_with_mem |
   rewrite Reads.reg_set_reg_same | rewrite Reads.reg_set_reg_other by discriminate | rewrite Basics.w64_idem |
   match goal with |-context[Bits.trunc (Instr.width_bits Instr.W64) (State.reg ?c ?r)] =>
     change (Bits.trunc (Instr.width_bits Instr.W64) (State.reg c r)) with (Bits.w64 (State.reg c r));
     rewrite (Basics.w64_small _ (Basics.reg_range c r)) end].
Local Ltac allowed_slot Place Ptr :=
 unfold Permissions.data_allowed;cbn [G.operand_reads];first [solve [intros ? ? []] |
 apply Permissions.single_span;unfold Step.ea;cbn [Instr.tuple Step.disp_value Step.writes_result];
 registers;rewrite Ptr;
 repeat match goal with |-context [Bits.w64 ?v]=>rewrite (Basics.w64_small v ltac:(lia)) end;
 apply (stack_span _ _ _ _ _ Place);cbn [Z.of_nat];lia].
Local Ltac after_instruction E :=
 first [apply Policy.some_inj in E;subst |
   cbn [Step.exec] in E;unfold State.store in E;
   match type of E with context[if ?b then _ else None]=>destruct b in E;[|discriminate] end;
   cbn [option_map] in E;injection E as <-].
Local Ltac preserved_register :=
 intros ? E;after_instruction E;cbn [Step.writes_result];registers;
 try apply Basics.w64_idem;
 try (rewrite Basics.w64_small by apply Basics.reg_range);reflexivity.
Local Ltac glue_reads Place Ptr :=
 first [solve [apply BlockAccess.without_reads;repeat constructor] |
 match type of Ptr with State.reg _ ?src=_=>
 try unfold BlockAccess.reads;
 lazymatch goal with |- BlockAccess.checks _ _ _ _ ((_,?i)::_) _ _ =>
 let dest:=lazymatch i with MOVrr W64 State.R12 src=>constr:(State.R12) | _=>constr:(src) end in
 eapply BlockAccess.follow_register with (dst:=dest);[exact Ptr|allowed_slot Place Ptr|preserved_register|
   clear Ptr;intros ? Ptr;glue_reads Place Ptr] end end].
Lemma send pol bias e : Return.placement e ->
 operands pol bias e 0 8 (fun c=>State.reg c State.RSI=Rows.frame e+768).
Proof.
 intro Place;destruct pol;unfold operands;BlockAccess.decode_operands;intros c Ptr;
 destruct (Return.stack_ok _ Place) as [[Lo Hi] _];unfold Rows.frame in Ptr;fold (sp e) in Ptr;
 glue_reads Place Ptr.
Qed.

Lemma to_ladder pol bias e : Return.placement e ->
 operands pol bias e 29 7 (fun c=>State.reg c State.R12=Rows.frame e+768).
Proof.
 intro Place;destruct pol;unfold operands;BlockAccess.decode_operands;intros c Ptr;
 destruct (Return.stack_ok _ Place) as [[Lo Hi] _];unfold Rows.frame in Ptr;fold (sp e) in Ptr;
 glue_reads Place Ptr.
Qed.

Lemma unwind pol bias e : Return.placement e ->
 operands pol bias e (LadderEntry.next pol) 4 (fun c=>State.reg c State.RSP=CandidateDigest.dst e).
Proof.
 intro Place;destruct pol;unfold operands;BlockAccess.decode_operands;intros c SP.
 all: set (t:=CandidateDigest.top e);change (State.reg c State.RSP=t-16-520) in SP.
 all: assert (Frame:sp e-16384<=t-536 /\ t+8<=sp e).
 all: try solve [unfold t,CandidateDigest.top,ScoreFrame.buffer,FramePointer.bottom;
    pose proof(Z.mod_pos_bound (ScoreFrame.top e-48) 64 ltac:(lia));unfold ScoreFrame.top,Rows.frame,sp in *;lia].
 all: destruct (Return.stack_ok _ Place) as [[Lo Hi] _];split;[intros ? ? []|intros u E].
 all: assert (Next:State.reg u State.RSP=t-16).
 all: try solve [apply Policy.some_inj in E;subst u;cbn [Step.writes_result];registers;
    change (Bits.w64 ((State.reg c State.RSP mod 2^64+520) mod 2^64)=t-16);
    rewrite SP;repeat match goal with |-context [?v mod 2^64]=>rewrite (Z.mod_small v (2^64) ltac:(lia)) end;
    rewrite Basics.w64_small by lia;ring].
 all: clear E;do 2 (eapply BlockAccess.pop_reads;[discriminate|eassumption|lia|apply (stack_span _ _ _ _ _ Place);cbn [Z.of_nat];lia|intros ? ?]).
 all: split;[unfold Permissions.data_allowed;cbn [G.operand_reads];apply Permissions.single_span;
   match goal with H:State.reg ?u State.RSP=_ |- context[State.reg ?u State.RSP] =>rewrite H end;
   apply (stack_span _ _ _ _ _ Place);cbn [Z.of_nat];lia|intros;exact I].
Qed.
