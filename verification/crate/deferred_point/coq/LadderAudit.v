(* The deferred ladder's statement, on the caller's core state: the production
   statement with the three top calls returning at the deferred offsets.
   Compiled as FullLadder.Audit. *)
From Coq Require Import List ZArith Lia.
From Machine.core Require Import Bits State.
From Machine.core Require Access.
From Machine.core.theory Require Import Program SysV ByteRanges.
From Machine.core.theory Require BlockAccess.
From Machine Require Import sym.regions.MemoryGeometry.
From Machine Require sym.regions.RegionAccess.
From ProofArithmetic Require Import Radix.
From Curve25519.group Require Import Affine Representation DoubleScalar.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.CachedAdd Require CachedAddABI.
From Ed25519Simd.StageRound Require ObjectBytes.
From Ed25519Simd.LadderStep Require LinkedBytes Callees Audit.
From Ed25519Simd.FullLadder Require Import LinkedBytes Operands Accumulator.
Import ListNotations. Local Open Scope Z_scope.
Module L := Ed25519Simd.LadderStep.LinkedBytes.
Module LA := Ed25519Simd.LadderStep.Audit.
Module G := Machine.core.Access.

(* The three direct calls of the top digit pair return inside the ladder. *)
Definition sites := [(776,L.double4_pc,Callees.dsize);(792,L.cached_pc,Callees.asize);(812,L.cached_pc,Callees.asize)].
Record arena slide pt base : Prop := {
 ladder_placement : LA.placement_ok slide (base-1344) 16 pt base;
 (* The seed and stage code use aligned moves on both buffers; the ladder
    step itself does not. *)
 point_aligned : pt mod 64=0;
 cache_aligned : base mod 64=0;
 direct_code : forall off target size,In (off,target,size) sites ->
   0<=slide+entry_pc+off<2^64 /\ ~(slide+target<=slide+entry_pc+off<slide+target+size)
}.

Definition images := [(entry_pc,Z.of_nat(length symbol_bytes));
 (stage_pc,Z.of_nat(length Ed25519Simd.StageRound.ObjectBytes.symbol_bytes));
 (L.wrapper_pc,LA.wrapper_size);(L.double4_pc,Callees.dsize);(L.cached_pc,Callees.asize)].
Definition staging pad := -64-pad-3520.
Definition pad_of c := reg c RSP mod 64.
Definition base_of c := reg c RSP+staging (pad_of c).
(* Read permissions for the whole ladder, fixed at entry. The pointer array
   determines which eight projective tables the caller makes available. *)
Definition texts := [(entry_pc,symbol_bytes);(stage_pc,Ed25519Simd.StageRound.ObjectBytes.symbol_bytes)] ++ LA.texts.
Definition read_ranges c := (reg c RSP-5032,5040)::(reg c RDI,1280)::external_ranges c.
Definition permissions slide c := G.Permissions (BlockAccess.image_byte slide texts)
 (RegionAccess.in_regions (read_ranges c)).
Record placement slide c : Prop := {
 entry_alignment : In (pad_of c) [8;24;40;56];
 frame_range : fits64 (reg c RSP-5032) 5041;
 point_stack : disjoint (reg c RDI) 1280 (reg c RSP-5032) 5040;
 child_layout : arena slide (reg c RDI) (base_of c);
 source_regions : forall a n,In (a,n) (external_ranges c) ->
   disjoint a n (reg c RDI) 1280 /\ disjoint a n (reg c RSP-5032) 5040;
 loaded_images : forall pc n,In (pc,n) images -> fits64 (slide+pc) n /\
   disjoint (slide+pc) n (reg c RDI) 1280 /\ disjoint (slide+pc) n (reg c RSP-5032) 5040
}.
(* Only the accumulator and the 5,032 bytes below the entry RSP are writable. *)
Definition footprint c x := reg c RDI<=x<reg c RDI+1280 \/ reg c RSP-5032<=x<reg c RSP.
Definition store_policy c := Policy (fun x=>((reg c RDI<=?x) && (x<?reg c RDI+1280)) ||
 ((reg c RSP-5032<=?x) && (x<?reg c RSP)))%bool.
Definition bits := CachedAddABI.flag_word.

(* The only machine in the production contract is the state received from
   the caller. It supplies the pointer array, the digits, and the return PC. *)
Definition full_ladder_contract := forall slide c full B A,
 rip c=w64(slide+entry_pc) ->
 (forall a bs,In (a,bs) texts -> loaded c (slide+a) bs) ->
 placement slide c -> reg c R9=bits full ->
 (forall a n,In (a,n) (external_ranges c) -> fits64 a n) ->
 signed_digits c -> valid_tables c B A ->
 exists n t,G.run (permissions slide c) (store_policy c) n c=Some t /\ returns_to c t /\
   let out:=buffer_words (byte t) (reg c RDI) in
   strict out /\ (forall j,(j<8)%nat -> represents_point full (point_values out j)
     (combination (number 16 (digit_list c RCX j)) (number 16 (digit_list c R8 j)) B (A j))) /\
   (full=false -> zero_t out).
