(* Shared flat-memory ABI for the in-place point routines. *)
From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.regions.Blocks sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Machine.core Require Import Bits State.
From Machine.core.theory Require Import Basics Images.
From Machine Require Import sym.regions.Transfers sym.regions.Operations sym.regions.RegionCore.
From Machine Require sym.regions.RegionRun.
From Ed25519Simd Require Import PointFrame.
Import ListNotations. Local Open Scope Z_scope.

Definition pad s := (reg s RSP - 8) mod 64.
Definition location s cache := Placement (fun r => match r with
  | 0%nat => reg s RSP - 1288 - pad s | 1%nat => reg s RDI | 2%nat => cache | _ => 0 end)
  (rip s) (State.load 8 s (reg s RSP)).
Definition policy loc gap := buffers_policy (origin loc point) (origin loc point+1280)
  (origin loc scratch-16) (entry_rsp loc gap).
Lemma sp s cache : entry_rsp (location s cache) (pad s) = reg s RSP.
Proof. unfold entry_rsp; change (reg s RSP-1288-pad s+1288+pad s=reg s RSP);ring. Qed.

Lemma readonly_point loc gap raw : point_placement loc (Z.of_nat (length raw)) gap ->
  readonly (code_base loc) [(0,raw)] (policy loc gap).
Proof.
  intros [Padding [_ [_ [_ [_ [_ [_ [_ [P S]]]]]]]]]. pose proof (padding_range _ Padding).
  apply buffers_readonly; unfold disjoint,entry_rsp in *;lia.
Qed.

(* The point routines keep RSP and RBP in the scratch frame, so aligning RSP
   depends on the frame origin alone. *)
Lemma aligned_point p l loc size gap c : point_placement loc size gap ->
  forallb RegionRun.keeps_stack (RegionRun.sites p)=true -> RegionRun.stack_regs scratch c=true ->
  forall fuel, RegionRun.aligned_path loc p l fuel c.
Proof.
  intros [_ [_ [_ [Frame _]]]] Keep Regs fuel.
  exact (RegionRun.stack_aligned p scratch loc Keep Frame l fuel c Regs).
Qed.

Lemma point_slots extra loc size gap :
  (forall r i, match extra r i with ReturnWords _ => False | _ => True end) ->
  point_placement loc size gap -> forall a, return_ok (point_layout extra) a=true ->
  w64 (address_of loc a)=address_of loc a.
Proof.
  intros Extra [Pad [_ [Frame [Align _]]]] [r d].
  unfold return_ok,access,point_layout;cbn [fst snd]. rewrite andb_true_iff,Z.eqb_eq. intros [Mod P].
  destruct (r =? scratch)%nat eqn:R.
  2: { destruct ((r =? point)%nat && _ && _); [discriminate|]. specialize (Extra r (d/64)).
       destruct (extra r (d/64)); contradiction || discriminate. }
  apply Nat.eqb_eq in R;subst r. destruct ((0<=?d/64) && (d/64<?20));[discriminate|].
  pose proof (Z.div_mod d 8 ltac:(lia)).
  pose proof (Z.div_mod (d/8) 8 ltac:(lia)) as Q. rewrite Z.div_div in Q by lia. change (8*8) with 64 in Q.
  pose proof (padding_range _ Pad). unfold fits64 in Frame. apply w64_small;unfold address_of;cbn [fst snd].
  destruct (d/64 =? -1) eqn:Private.
  - apply Z.eqb_eq in Private. change (Z.testbit (Z.lor (2^6) (2^7)) (d/8 mod 8)=true) in P.
    rewrite Z.lor_spec,!Z.pow2_bits_eqb in P by lia. apply orb_true_iff in P as [P|P];apply Z.eqb_eq in P;lia.
  - destruct (d/64 =? 20) eqn:Saved; [|discriminate]. apply Z.eqb_eq in Saved.
    pose proof (Z.mod_pos_bound (d/8) 8 ltac:(lia)). assert (1280<=d<=1336) by lia.
    pose proof (Z.div_mod (origin loc scratch) 64 ltac:(lia)). set (limit := 2^64/64).
    assert (Full : 64*limit=2^64) by reflexivity.
    assert (origin loc scratch/64 + 21 <= limit) by lia. lia.
Qed.

Definition read_regions loc gap (extra:list (Z*Z)) :=
 [(origin loc point,1280); (origin loc scratch-16,1312+gap)] ++ extra.
Definition permissions loc gap raw extra := RegionAccess.permissions loc raw (read_regions loc gap extra).

Lemma row_span loc gap size extra a : point_placement loc size gap ->
 vector_in scratch 1280 a \/ vector_in point 1280 a ->
 RegionAccess.G.span_ok (RegionAccess.in_regions (read_regions loc gap extra)) (address_of loc a) 64=true.
Proof.
 intros [Pad [Point [Stack _]]] [S|P].
 - destruct a as [r d];destruct S as [R [L [H _]]];cbn [fst snd] in *;subst r.
   pose proof (padding_range _ Pad). unfold address_of;cbn [fst snd].
   eapply RegionAccess.span_region with (base:=origin loc scratch-16) (size:=1312+gap);
     [cbn [read_regions In app];tauto|exact (proj1 Stack)|exact (proj2 Stack)|lia|].
   change (origin loc scratch+d+64<=origin loc scratch-16+(1312+gap));lia.
 - eapply RegionAccess.vector_region;[|exact Point|exact P];cbn [read_regions In app];tauto.
Qed.

Lemma permitted_reads loc gap raw extra l c : point_placement loc (Z.of_nat(length raw)) gap ->
 (forall a,return_memory c a=if ptr_eq a (caller_slot gap) then Some Caller else None) ->
 RegionAccess.vectors loc l (RegionAccess.in_regions (read_regions loc gap extra)) ->
 RegionAccess.covers loc l raw (RegionAccess.pop_region loc c (writable_byte loc gap)) (permissions loc gap raw extra).
Proof.
 intros [Pad [Point [Stack _]]] Entry Vector;pose proof (padding_range _ Pad).
 apply RegionAccess.covers_initial;[exact Vector| |].
 - intros a v;rewrite Entry;eapply RegionAccess.single_return.
   eapply RegionAccess.span_region with (base:=origin loc scratch-16) (size:=1312+gap);
     [cbn [read_regions In app];tauto|exact (proj1 Stack)|exact (proj2 Stack)| |];
     change (address_of loc (caller_slot gap)) with (origin loc scratch+(1288+gap));lia.
 - intros x [P|S];unfold fits64,entry_rsp in *;split;try lia.
   + eapply RegionAccess.byte_region;[|exact P];cbn [read_regions In app];tauto.
   + eapply RegionAccess.byte_region with (base:=origin loc scratch-16) (size:=1312+gap);
       [cbn [read_regions In app];tauto|lia].
Qed.
