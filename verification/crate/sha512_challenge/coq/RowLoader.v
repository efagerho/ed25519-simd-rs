(* From the shared Rows subroutine entry to its caller's return address. *)
From Coq Require Import ZArith List Bool Lia.
From Machine.core Require Import Bits State Step.
From Machine.core.theory Require Import Basics Reads Program Permissions.
From Ed25519Simd.Sha512Challenge Require Import RowDispatch MixedRows.
From Ed25519Simd.Sha512Challenge Require Image RowFrame RowReturn FastRows RowSelect CoreTail.
Import ListNotations. Local Open Scope Z_scope.

Local Opaque Image.offset Image.listing.
Lemma fast_return code origin s :
 RowReturn.linked_at code Image.FullAdvance RowReturn.advance -> FastRows.native code ->
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(FastRows.offset 0)) -> reg s RSP+8<=2^64 ->
 (forall j,(j<8)%nat -> fits s j /\ FastRows.eligible s j) ->
 exists n t,Guard.run (permissions code origin (RowReturn.read_set s)) CoreTail.no_stores n s=Some t /\
 RowReturn.returned s t.
Proof.
 intros Link Rows Map Lo Hi Entry Stack Bounds.
 destruct (Rows _ _ Map Lo Hi Entry Bounds) as [n [u [Run [At Prefix]]]].
 destruct (RowReturn.finish_rows _ _ _ _ _ Link (loaded_after _ _ _ _ _ _ Run Map) Lo Hi At Stack Prefix)
   as [t [Exit Result]].
 exists (n+2)%nat,t;split;[|exact Result].
 eapply run_append;eapply run_weaken_reads;[|exact Run| |exact Exit];intros x A;apply orb_true_iff;auto.
Qed.

Definition readable s x := within (reg s R11) 64 x || RowReturn.read_set s x.
Definition native code := forall origin s,
 loaded s origin code -> 0<=origin -> origin+Z.of_nat(length code)<=2^64 ->
 rip s=w64(origin+Z.of_nat(pos Image.Rows)) -> reg s R11+64<=2^64 ->
 reg s R8+64<2^64 -> reg s RSP+8<=2^64 -> (forall j,(j<8)%nat -> fits s j) ->
 exists n t,Guard.run (permissions code origin (readable s)) CoreTail.no_stores n s=Some t /\
 RowReturn.returned s t.

Theorem checked code : RowSelect.linked code -> RowReturn.linked_at code Image.FullAdvance RowReturn.advance ->
 FastRows.native code -> RowReturn.native code -> native code.
Proof.
 intros Test Advance Fast Mixed origin s Map Lo Hi Entry Lengths Offset Stack Bounds.
 destruct (RowSelect.select _ _ _ Test Map Lo Hi Entry Lengths Offset) as [u [Select [At [M G V]]]].
 assert (Args:inputs s u) by (constructor;assumption).
 assert (SP:reg u RSP=reg s RSP) by (apply G;repeat split;discriminate).
 assert (Off:reg u R8=reg s R8) by (apply G;repeat split;discriminate).
 assert (Fits:forall j,(j<8)%nat -> fits u j) by
   (intros j J;apply (proj2(proj1(proj2(data_at _ _ Args j)))),Bounds,J).
 pose proof (loaded_after _ _ _ _ _ _ Select Map) as MapU.
 assert (Body:exists n t,Guard.run (permissions code origin (RowReturn.read_set u)) CoreTail.no_stores n u=Some t /\
    RowReturn.returned u t).
 { destruct (RowSelect.selected s) as [[Route All]|Route];rewrite Route in At.
   - apply (fast_return code origin u Advance Fast MapU Lo Hi At ltac:(now rewrite SP)).
     intros j J;split;[apply Fits,J|]. destruct (input_rows _ _ Args j) as [L _].
     unfold FastRows.eligible;rewrite L,Off;apply (All j J).
   - apply (Mixed origin u MapU Lo Hi At ltac:(now rewrite SP) Fits). }
 destruct Body as [n [t [Run Result]]].
 exists (5+n)%nat,t;split.
 - eapply run_append;eapply run_weaken_reads;[|exact Select| |exact Run].
   + intros x A;apply orb_true_iff;now left.
   + intros x R;apply orb_true_iff;right;apply orb_true_iff in R as [Read|Slot];apply orb_true_iff.
     * left;apply existsb_exists in Read as [j [J Read]];apply existsb_exists;exists j;split;[exact J|].
       now rewrite <-(proj1(data_at _ _ Args j)).
     * right;now rewrite <-SP.
 - apply (RowReturn.initial_frame s u t);[constructor;assumption|exact Result].
Qed.
