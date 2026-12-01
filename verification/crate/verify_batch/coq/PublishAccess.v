(* The prepared table pointers and eligibility bytes are published directly
   to the caller. The only data inputs are the offsets and the saved frame. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Policy Images Reads.
From Machine Require sym.regions.RegionAccess.
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.VerifyBatch Require UnwindAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.
Local Notation code:=CommonBytes.symbol_bytes.
Local Notation origin:=CommonBytes.address.

Definition permissions bias top:=G.Permissions (Permissions.within (bias+origin) (Z.of_nat(length code)))
 (RegionAccess.in_regions [(bias+origin+274,16);(top-40,48)]).

Section Publication.
Variables (bias top:Z) (writes:policy).
Local Notation o:=(bias+origin).
Local Notation p:=(permissions bias top).
Local Notation imgs:=[(origin,code)].
Hypothesis immutable:Images.readonly bias imgs writes.
Hypotheses (fit:0<=o /\ o+Z.of_nat(length code)<=2^64) (stack:112<=top /\ top+8<2^64).
Local Lemma executable : BlockAccess.executable (G.executable p) bias imgs.
Proof. intros a bs [E|[]] j J;injection E as <- <-;apply Permissions.within_spec;lia. Qed.

Local Definition frame s:=reg s RSP=top-104.
Local Lemma pointers : BlockAccess.block_contract p writes o code 185 13 frame (fun s=>rip s=w64(o+260) /\ frame s).
Proof.
 destruct fit as [Lo Hi];change (o+290<=2^64) in Hi;BlockAccess.decode_operands.
 Local Ltac data := intros s _;first [solve [intros ? ? []]|
   unfold Permissions.data_allowed;apply Permissions.single_span;unfold ea;cbn [tuple disp_value];
   rewrite Basics.w64_small by lia;eapply RegionAccess.span_region with (base:=o+274) (size:=16);
   [now left|lia|lia|cbn [Z.of_nat];lia|cbn [Z.of_nat];lia]].
 Local Ltac keep := intros s t P E;BlockAccess.successful E;exact P.
 do 12 (apply BlockAccess.invariant_cons;[data|keep|]).
 intros s P;split;[intros ? ? []|intros t E;BlockAccess.successful E;split].
 - cbn [BlockAccess.checks];rewrite Reads.rip_with_pc;f_equal;cbn [Z.of_nat];ring.
 - exact P.
Qed.

Theorem returned : BlockAccess.fragment p writes bias imgs (13+7)
 (fun s=>rip s=w64(o+185) /\ frame s) (fun _=>True).
Proof.
 eapply BlockAccess.compose;[exact immutable| |].
 - apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ immutable executable (or_introl eq_refl)),pointers.
 - apply (BlockAccess.symbol_fragment _ _ _ _ _ _ _ _ _ _ immutable executable (or_introl eq_refl)).
   exists UnwindAccess.restore_ops;split;[vm_compute;reflexivity|split;[reflexivity|]].
   intros s SP;apply (UnwindAccess.restore_reads _ _ _ _ top);[exact SP|lia|lia|].
   intros a L H;eapply RegionAccess.span_region with (base:=top-40) (size:=48);[now right;left|lia|lia|lia|cbn [Z.of_nat];lia].
Qed.
End Publication.
