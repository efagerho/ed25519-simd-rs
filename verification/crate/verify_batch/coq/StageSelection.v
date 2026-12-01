(* A short window copies eight descriptors, repeating the last live row.
   A full window reads the descriptors in place. The permissions on a
   window are fixed before either branch executes. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.cursors.ScalarBytes sym.cursors.WordSemantics
 sym.cursors.InstructionRoute sym.cursors.MappedFetch sym.regions.MemoryGeometry.
From Machine.core Require Bits State Instr Step.
From Machine.core.theory Require Permissions Basics BlockAccess Policy.
From Machine Require Import sym.cursors.Related.
From Machine Require sym.cursors.FetchAccess sym.regions.RegionAccess sym.cursors.StateView.
From Ed25519Simd.VerifyBatch Require Import Image Return.
From Ed25519Simd.VerifyBatch Require ChunkRows StageAccess.
Import ListNotations. Local Open Scope Z_scope.
Module G:=Machine.core.Access.

Definition ranges base n f := [(base,40*ChunkRows.active n);(f+936,8);
 (f,if (n<?8)%nat then 320 else 0)].

Section Window.
Variables (pc o:Z) (dst:target->Z) (text:list Z) (e:cpu) (first n:nat).
Hypotheses (shape:matches pc dst text) (place:placement e) (fit:fits64 o (Z.of_nat(length text)))
 (ro:forall x,o<=x<o+Z.of_nat(length text) -> ~writable e x)
 (borrow:ChunkRows.readable e) (live:(0<n)%nat) (total:(first+n=Scatter.count e)%nat).
Local Notation base:=(ChunkRows.base e first).
Local Notation f:=(Rows.frame e).
Local Notation areas:=(ranges base n f).
Local Notation perm:=(StageAccess.permissions o text areas).
Local Notation certified:=(FetchAccess.checked perm (store_policy e) (writable e) o text).

Local Lemma frame_fit : fits64 f 960.
Proof. clear -place;destruct (stack_ok _ place) as [[L H] _];unfold fits64,Rows.frame,sp in *;lia. Qed.

Local Lemma block off k s cf pre :
 BlockAccess.operands perm (store_policy e) o text off k pre ->
 (forall ks c,well_formed s -> related s cf ks c -> pre c) ->
 certified k (ScalarBytes.State (Running off) s cf).
Proof.
 clear live total borrow shape place;intros Ops P;eapply FetchAccess.checked_block;[intro x;symmetry;apply store_policy_spec|
   exact fit|exact ro| |exact Ops|exact P].
 intros j J;apply Permissions.within_spec;lia.
Qed.

Theorem staged delta before chosen cf : StageAccess.bound text delta ->
 ChunkRows.selected e first n before chosen ->
 certified 42 (ScalarBytes.State (Running 82) (StateView.cpu chosen) cf).
Proof.
 clear live total;intros Decode Chosen.
 set(row:=State.reg chosen State.RBX).
 assert (Area:In (row,320) areas).
 { unfold ranges;destruct (Nat.ltb_spec n 8) as [Short|Full].
   - unfold row;rewrite (ChunkRows.padded_base _ _ _ _ _ Chosen Short);do 2 right;now left.
   - unfold row;rewrite (ChunkRows.next_base _ _ _ _ _ Chosen Full);left;unfold ChunkRows.active.
     now rewrite Nat.min_r by lia. }
 eapply block;[exact (StageAccess.transpose _ _ _ _ _ row f Decode Area
   (or_intror (or_introl eq_refl)) (proj1(ChunkRows.row_area _ _ _ _ _ Chosen)) frame_fit)|].
 intros ks c W R;split;[exact (rd_reg _ _ _ _ W R State.RBX)|
   exact (eq_trans (rd_reg _ _ _ _ W R State.RSP) (proj1(ChunkRows.stack _ _ _ _ _ Chosen)))].
Qed.
End Window.
