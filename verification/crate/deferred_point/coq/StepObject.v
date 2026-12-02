(* The deferred ladder step on the core machine: the wrapper's checked run
   and the composition of its two deferred doublings, the private affine
   addition and the two public additions into the ladder formula. Compiled
   as LadderStep.Object. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Program.
From Machine Require Import sym.regions.FlatMemory sym.regions.RegionCore.
From Ed25519Simd Require Import Wide51 PointResults.
From Curve25519 Require Import Edwards.
From Curve25519.group Require Import Representation.
From Ed25519Simd.CachedAdd Require Import CachedAddABI.
From Ed25519Simd.LadderStep Require Import LinkedBytes Callees Schedule Audit.
From Ed25519Simd.LadderStep Require Import Wrapper.
Local Open Scope Z_scope.

Theorem assembled_deferred_ladder_step_correct : ladder_contract.
Proof.
 intros slide sc pad full s pt cache Place Code PC SP Flag Bound Odd Base Even.
 destruct (wrapper slide sc pad pt cache full Place s Code PC SP eq_refl eq_refl Flag)
   as (k & t & Run & Ret & w1 & w2 & w3 & w4 & D1 & A2 & D3 & A4 & A5).
 exists k,t;split;[exact Run|split;[exact Ret|]].
 assert (V:has_value (words s pt) (fun j=>point_values (words s pt) j)) by (intros j J c C;reflexivity).
 destruct (double_values true _ _ _ V Bound D1) as [B1 V1].
 destruct (add_values false false false _ _ _ _ V1 (handoff_bounds _ _ B1) Odd A2) as [B2 V2].
 destruct (double_values true _ _ _ V2 (strict_loose _ B2) D3) as [B3 V3].
 destruct (add_values true true true _ _ _ _ V3 (handoff_bounds _ _ B3) Base A4) as [B4 V4].
 destruct (add_values false full false _ _ _ _ V4 (handoff_bounds _ _ B4) Even A5) as [B5 V5].
 split;[exact B5|split;[exact V5|split;[exact (proj1 A5)|]]].
 intros j P O Bp E Lane Repr OddCache BaseCache EvenCache.
 eapply represents_equivalent;[exact (V5 j Lane)|].
 now apply ladder_represents.
Qed.
