From Coq Require Import List ZArith Lia.
From Machine Require Import sym.cursors.LinkedCalls sym.regions.FlatMemory sym.regions.MemoryGeometry.
From Curve25519.group Require Import Affine Representation.
From ProofArithmetic Require Import Radix.
From Ed25519Simd Require Import Wide51.
From Curve25519.group Require Import DoubleScalar.
From Ed25519Simd.FullLadder Require Import LinkedBytes Program Operands Execution Native.
From Ed25519Simd.LadderStep Require Audit LinkedBytes.
Import ListNotations. Local Open Scope Z_scope.

Definition images := [(entry_pc,Z.of_nat(length symbol_bytes));
 (stage_pc,Z.of_nat(length Ed25519Simd.StageRound.ObjectBytes.symbol_bytes));
 (L.wrapper_pc,LA.wrapper_size);(L.double4_pc,Callees.dsize);(L.cached_pc,Callees.asize)].
Definition pad_of s := regs s 4%nat mod 64.
Definition base_of s := regs s 4%nat+staging (pad_of s).
Definition external_ranges s := [(regs s 6%nat,64);(regs s 2%nat,273*120);
 (regs s 1%nat,512);(regs s 8%nat,512)] ++ map (fun j=>(SA.key_table s j,17*160)) (seq 0 8).
(* Read permissions for the whole ladder, fixed at entry. The pointer array
   determines which eight projective tables the caller makes available. *)
Definition texts := [(entry_pc,symbol_bytes);(stage_pc,Ed25519Simd.StageRound.ObjectBytes.symbol_bytes)] ++ LA.texts.
Definition read_ranges s := (regs s 4%nat-5032,5040)::(regs s 7%nat,1280)::external_ranges s.
Definition permissions slide s := RegionAccess.G.Permissions (BlockAccess.image_byte slide texts)
 (RegionAccess.in_regions (read_ranges s)).
Lemma leaf_fetch slide x : BlockAccess.image_byte slide LA.texts x=true ->
 BlockAccess.image_byte slide texts x=true.
Proof. unfold texts,BlockAccess.image_byte;rewrite existsb_app;intro H;apply Bool.orb_true_iff;now right. Qed.

Lemma leaf_read slide s pad : 0<=pad<=64 -> forall x,
 RegionAccess.G.readable (LA.permissions slide (base_of s-1344) pad (regs s 7%nat) (base_of s)) x=true ->
 RegionAccess.G.readable (permissions slide s) x=true.
Proof.
 intros Pad x Read;apply existsb_exists in Read as [[a n] [Member X]];apply Permissions.within_spec in X.
 destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-.
 - eapply RegionAccess.byte_region;[right;left;reflexivity|exact X].
 - eapply RegionAccess.byte_region;[left;reflexivity|];unfold base_of,staging,pad_of in X;
     pose proof (Z.mod_pos_bound (regs s 4%nat) 64 ltac:(lia));lia.
 - change (base_of s-1344-16<=x<base_of s-1344-16+(1344+pad)) in X.
   eapply RegionAccess.byte_region;[left;reflexivity|];unfold base_of,staging,pad_of in X;
     pose proof (Z.mod_pos_bound (regs s 4%nat) 64 ltac:(lia));lia.
Qed.
Record placement slide s : Prop := {
 entry_alignment : In (pad_of s) [8;24;40;56];
 frame_range : fits64 (regs s 4%nat-5032) 5041;
 point_stack : disjoint (regs s 7%nat) 1280 (regs s 4%nat-5032) 5040;
 child_layout : arena slide (regs s 7%nat) (base_of s);
 source_regions : forall a n,In (a,n) (external_ranges s) ->
   disjoint a n (regs s 7%nat) 1280 /\ disjoint a n (regs s 4%nat-5032) 5040;
 loaded_images : forall pc n,In (pc,n) images -> fits64 (slide+pc) n /\
   disjoint (slide+pc) n (regs s 7%nat) 1280 /\ disjoint (slide+pc) n (regs s 4%nat-5032) 5040
}.
From Machine Require sym.cursors.StateView sym.regions.RegionABI.
From Machine.core Require State Bits.
From Machine.core.theory Require Program.

Definition footprint e x := regs e 7%nat<=x<regs e 7%nat+1280 \/
 regs e 4%nat-5032<=x<regs e 4%nat.
Definition store_policy e := RegionABI.buffers_policy (regs e 7%nat) (regs e 7%nat+1280)
 (regs e 4%nat-5032) (regs e 4%nat).

(* The only machine in the production contract is the state received from
   the caller. It supplies the pointer array, the digits, and the return PC. *)
Definition full_ladder_contract := forall slide c full B A,
 let e:=StateView.cpu c in
 State.rip c=Bits.w64(slide+entry_pc) ->
 (forall a bs,In (a,bs) texts -> Machine.core.theory.Program.loaded c (slide+a) bs) ->
 placement slide e -> regs e 9%nat=bits full ->
 (forall a n,In (a,n) (external_ranges e) -> fits64 a n) ->
 (forall r j k,(r=1%nat \/ r=8%nat) -> (j<8)%nat -> (k<64)%nat -> -8<=digits e r j k<8) ->
 valid_tables e B A ->
 RegionABI.checked_routine (permissions slide e) (store_policy e) c (fun t=>
   let out:=RegionABI.words t (State.reg c State.RDI) in
   strict out /\ (forall j,(j<8)%nat -> represents_point full (point_values out j)
     (combination (number 16 (digit_list e 1 j)) (number 16 (digit_list e 8 j)) B (A j))) /\
   (full=false ->zero_t out)).
