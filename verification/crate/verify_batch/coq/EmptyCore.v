(* The empty branch fetches four instructions and reads the caller's return
   address. Its executable and readable intervals are independent. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core Require Import Bits State Instr Encode Decode Step.
From Machine.core Require Access.
From Machine.core.theory Require Import Basics RoundTrip Program.
From Machine.core.theory Require Permissions.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.MemoryGeometry.
From Machine Require Import sym.cursors.Correspond sym.cursors.Related.
From Ed25519Simd.VerifyBatch Require Import Image Scatter Return.
Import ListNotations. Local Open Scope Z_scope.
Module Guard := Machine.core.Access.
Module GuardFacts := Machine.core.theory.Permissions.

Definition at_offset text off n op := Decode.decode (skipn off text)=Some(n,op).
Definition image text :=
  at_offset text 0 3 (TESTrr W64 RSI RSI) /\
  at_offset text 3 6 (JCC CondE false (offset Empty-9)) /\
  at_offset text (Z.to_nat(offset Empty)) 5 (MOVri32 RAX 1) /\
  at_offset text (Z.to_nat(offset Empty+5)) 1 Instr.RET.

Definition access origin (text:list Z) stack :=
 Guard.Permissions (GuardFacts.within origin (Z.of_nat(length text))) (GuardFacts.within stack 8).
Definition no_stores := State.Policy (fun _ => false).

Theorem returns origin text e carry ks c :
 image text -> fits64 origin (Z.of_nat(length text)) ->
 State.bytes_at (LinkedCalls.mem e) origin text ->
 well_formed e -> BitWords.word64 (sp e+8) -> count e=0%nat ->
 related e carry ks c -> State.rip c=w64 origin ->
 exists t, Guard.run (access origin text (sp e)) no_stores 4 c=Some t /\
 let '(ip,final):=empty_return e in related final (Some false) ks t /\ State.rip t=w64 ip.
Proof.
 intros [D0 [D1 [D2 D3]]] [Lo Hi] M W Stack N R PC.
 unfold at_offset in *.
 assert (Size:(610<=length text)%nat).
 { destruct (decode_sound _ _ _ D3) as [_ [_ Enc]].
   apply (f_equal (@length Z)) in Enc;rewrite length_firstn,length_skipn in Enc.
   change (Nat.min 1 (length text-609)=1)%nat in Enc;lia. }
 assert (Map:loaded c origin text) by (exact (rd_image W R M)).
 assert (RS:State.reg c RSI=0).
 { rewrite (rd_reg _ _ _ _ W R). unfold count in N;pose proof (proj1 W 6%nat);change (regs e 6%nat=0).
   unfold BitWords.word64 in *;lia. }
 assert (SP:State.reg c RSP=sp e) by apply (rd_reg _ _ _ _ W R).
 assert (P:State.rip c=origin) by (rewrite PC;apply w64_small;lia).
 set (a:=State.with_pc (State.set_flags c (Some true) (Some false)) (origin+3)).
 set (b:=State.with_pc a (origin+604)).
 set (d:=State.with_pc (State.set_reg b RAX 1) (origin+609)).
 assert (Pa:State.rip a=origin+3) by (apply w64_small;lia).
 assert (Pb:State.rip b=origin+604) by (apply w64_small;lia).
 assert (Pd:State.rip d=origin+609) by (apply w64_small;lia).
 assert (S0:Guard.step (access origin text (sp e)) no_stores c=Some a).
 { unfold access;rewrite (GuardFacts.in_image (GuardFacts.within (sp e) 8) no_stores c origin text 0%nat _ _ Lo Hi Map ltac:(change (State.rip c=origin+0);lia) D0 ltac:(lia) eq_refl).
   cbn [Step.exec]. rewrite RS,P. reflexivity. }
 assert (S1:Guard.step (access origin text (sp e)) no_stores a=Some b).
 { unfold access;rewrite (GuardFacts.in_image (GuardFacts.within (sp e) 8) no_stores a origin text 3%nat _ _ Lo Hi (Map:loaded a origin text) Pa D1 ltac:(lia) eq_refl).
   cbn [Step.exec Step.holds];rewrite Pa. change (Some(State.with_pc a (origin+3+6+595))=Some b).
   unfold b;replace (origin+3+6+595) with (origin+604) by ring;reflexivity. }
 assert (S2:Guard.step (access origin text (sp e)) no_stores b=Some d).
 { unfold access;rewrite (GuardFacts.in_image (GuardFacts.within (sp e) 8) no_stores b origin text (Z.to_nat(offset Empty)) _ _ Lo Hi (Map:loaded b origin text) Pb D2 ltac:(lia) eq_refl).
   cbn [Step.exec];rewrite Pb. change (Some(State.with_pc (State.set_reg b RAX 1) (origin+604+5))=Some d). unfold d;replace (origin+604+5) with (origin+609) by ring; reflexivity. }
 assert (Data:Guard.span_ok (GuardFacts.within (sp e) 8) (State.reg d RSP) 8=true).
 { change (State.reg d RSP) with (State.reg c RSP);rewrite SP;apply GuardFacts.span_within;
     pose proof (proj1 W 4%nat);unfold sp,BitWords.word64 in *;lia. }
 set (t:=State.with_pc (State.set_reg d RSP (w64(State.reg d RSP+8))) (State.load 8 d (State.reg d RSP))).
 assert (S3:Guard.step (access origin text (sp e)) no_stores d=Some t).
 { unfold access;rewrite (GuardFacts.in_image (GuardFacts.within (sp e) 8) no_stores d origin text (Z.to_nat(offset Empty+5)) _ _ Lo Hi (Map:loaded d origin text) Pd D3 ltac:(lia));[reflexivity|].
   change (Guard.span_ok (GuardFacts.within (sp e) 8) (State.reg d RSP) 8 && true=true);rewrite Data;reflexivity. }
 exists t;split;[cbn [Guard.run];now rewrite S0,S1,S2,S3|].
 assert (A:related (ScalarBytes.with_zf e true) (Some false) ks a).
 { apply wr_pc,(wr_flags e carry ks c);[reflexivity|reflexivity|exact R]. }
 assert (B:related (ScalarBytes.with_zf e true) (Some false) ks b) by (apply wr_pc,A).
 assert (D:related (set (ScalarBytes.with_zf e true) 0 1) (Some false) ks d).
 { apply wr_pc,(wr_reg _ _ _ _ RAX);[reflexivity|exact B]. }
 split.
 - apply wr_pc,(wr_reg _ _ _ _ RSP);[|exact D].
   change (State.reg d RSP) with (State.reg c RSP);rewrite SP;reflexivity.
 - unfold t,State.rip;cbn [State.pc]. change (State.load 8 d (State.reg d RSP)) with (State.load 8 c (State.reg c RSP)).
   rewrite SP,(rd_word _ _ _ _ W R).
   change (w64 (ByteRanges.read_word (LinkedCalls.mem e) (sp e)) =
           w64 (w64 (ByteRanges.read_word (LinkedCalls.mem e) (w64 (sp e))))).
   rewrite w64_idem,(w64_small (sp e) (proj1 W 4%nat));reflexivity.
Qed.
