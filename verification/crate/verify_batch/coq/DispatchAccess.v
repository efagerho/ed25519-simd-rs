From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Images.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.VerifyBatch Require Image HashEntry.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition hash_permissions o (text:list Z) frame:=G.Permissions (Permissions.within o (Z.of_nat(length text)))
 (RegionAccess.in_regions [(frame+832,8);(frame+704,64)]).

Local Ltac test_one :=
 intros s [AX SP];eapply BlockAccess.test_fallthrough;[rewrite AX;discriminate|];
 intros t PC Keep;split;[rewrite PC;f_equal;cbn [Z.of_nat];ring|now rewrite Keep].

Lemma hash_arguments writes o pc text f : HashEntry.bound pc text -> 0<=f -> f+840<=2^64 ->
 BlockAccess.operands (hash_permissions o text f) writes o text 393 10 (fun s=>reg s RSP=f).
Proof.
 intros [_ [_ [_ Bind]]] L H;exists (HashEntry.call pc);split;[exact Bind|split;[reflexivity|]].
 intros s SP;split.
 { unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;cbn [tuple disp_value];rewrite SP,Basics.w64_small by lia.
   eapply RegionAccess.span_region with (base:=f+832) (size:=8);[now left|lia|lia|lia|cbn [Z.of_nat];lia]. }
 intros a Load;BlockAccess.successful Load;split;[intros ? ? []|intros b Test];BlockAccess.successful Test.
 split.
 { apply Permissions.masked_qwords_allowed;[discriminate|intros j J _]. unfold ea;cbn [disp_value];
   change (G.span_ok (G.readable(hash_permissions o text f)) (w64(reg s RSP+0+11*64)+8*Z.of_nat j) 8=true).
   rewrite SP,Basics.w64_small by lia;eapply RegionAccess.span_region with (base:=f+704) (size:=64);
     [now right;left|lia|lia|lia|cbn [Z.of_nat];lia]. }
 intros;apply BlockAccess.without_reads;repeat constructor.
Qed.

Theorem hash writes bias pc dst text f : Image.matches pc dst text -> HashEntry.bound pc text ->
 0<=f -> f+840<=2^64 -> Images.readonly bias [(pc,text)] writes ->
 BlockAccess.fragment (hash_permissions (bias+pc) text f) writes bias [(pc,text)] (2+10)
 (fun s=>rip s=w64(bias+pc+385) /\ reg s RAX=1 /\ reg s RSP=f) (fun _=>True).
Proof.
 intros Shape Bind L H RO.
 assert (X:BlockAccess.executable (G.executable(hash_permissions (bias+pc) text f)) bias [(pc,text)]).
 { intros a bs [E|[]] j J;injection E as <- <-;apply Permissions.within_spec;lia. }
 eapply BlockAccess.compose with (mid:=fun s=>rip s=w64(bias+pc+393) /\ reg s RSP=f);[exact RO| |].
 - apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ RO X (or_introl eq_refl)).
   BlockAccess.decode_operands_from Image.local_code ltac:(destruct Shape as [<- _];reflexivity);test_one.
 - apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ RO X (or_introl eq_refl));exact (hash_arguments _ _ _ _ _ Bind L H).
Qed.
