From Coq Require Import ZArith Lia List.
From Machine.core Require Bits State Access.
From Machine.core.theory Require Program SysV ByteRanges.
From Machine Require sym.regions.MemoryGeometry.
From ProofArithmetic Require Import Radix.
From Curve25519 Require Import Field Scalar Edwards Radix51.
From Curve25519.group Require Import PrimeField Affine Representation Decompression SignedMultiple.
From Ed25519Simd Require Import Wide51.
From Ed25519Simd.Scalar Require Import ScalarSpec.
From Ed25519Simd.Scalar Require ObjectBytes.
From Ed25519Simd.FullLadder Require Import Operands.
From Ed25519Simd.FullLadder Require Audit Object LinkedBytes.
From Ed25519Simd.Radix16 Require Audit Object LinkedBytes.
Local Open Scope Z_scope.

(* Combine the reducer's checked return and the full ladder's checked run.
   The call boundary passes the same 512 digit bytes to R8. *)
Module D := Ed25519Simd.Radix16.Audit.
Module F := Ed25519Simd.FullLadder.Audit.
Definition challenge c j := lane_input (ByteRanges.buffer_words (State.byte c) (State.reg c State.RSI)) j mod L.
Definition first_digits l j := D.signed_digits (State.byte l) (State.reg l State.RCX) j.
Definition candidate c l B A j :=
 plus (scale (number 16 (first_digits l j)) B) (scale (-challenge c j) (A j)).

(* The reducer starts at c, the ladder at l. The ladder's entry conditions are
   those of its contract. *)
Record call_inputs (full:bool) slide c l B A : Prop := {
  digest_code : Program.loaded c (slide + Radix16.LinkedBytes.wrapper_pc) Radix16.LinkedBytes.symbol_bytes /\
    Program.loaded c (slide + Radix16.LinkedBytes.reducer_pc) Ed25519Simd.Scalar.ObjectBytes.symbol_bytes;
  digest_entry : State.rip c = Bits.w64 (slide + Radix16.LinkedBytes.wrapper_pc);
  digest_layout : D.placement (State.reg c State.RSP) (State.reg c State.RDI) (State.reg c State.RSI)
    (slide + Radix16.LinkedBytes.wrapper_pc) (D.size Radix16.LinkedBytes.symbol_bytes)
    (slide + Radix16.LinkedBytes.reducer_pc) (D.size Ed25519Simd.Scalar.ObjectBytes.symbol_bytes);
  ladder_entry : State.rip l = Bits.w64 (slide + FullLadder.LinkedBytes.entry_pc);
  ladder_code : forall a bs, In (a,bs) F.texts -> Program.loaded l (slide + a) bs;
  ladder_layout : F.placement slide l;
  ladder_mode : State.reg l State.R9 = F.bits full;
  ladder_ranges : forall a n, In (a,n) (external_ranges l) -> MemoryGeometry.fits64 a n;
  ladder_digits : forall j k, (j < 8)%nat -> (k < 64)%nat -> -8 <= digit l State.RCX j k < 8;
  ladder_tables : valid_tables l B A
}.
Definition reduce_run slide c n mid :=
  Access.run (D.permissions c (slide + Radix16.LinkedBytes.wrapper_pc) Radix16.LinkedBytes.symbol_bytes
    (slide + Radix16.LinkedBytes.reducer_pc) Ed25519Simd.Scalar.ObjectBytes.symbol_bytes)
    (D.store_policy c) n c = Some mid.
Definition ladder_run slide l m t :=
  Access.run (F.permissions slide l) (F.store_policy l) m l = Some t.
(* The two callee runs meet at the reducer's 512 output bytes. *)
Definition passes_digits c l mid := forall j, (j < 8)%nat ->
  D.signed_digits (State.byte l) (State.reg l State.R8) j =
  D.signed_digits (State.byte mid) (State.reg c State.RDI) j.

Definition product_correct (full:bool) := forall slide c l B A, call_inputs full slide c l B A ->
 exists n mid, reduce_run slide c n mid /\ SysV.returns_to c mid /\
 (passes_digits c l mid -> exists m t, ladder_run slide l m t /\ SysV.returns_to l t /\
   let out := ByteRanges.buffer_words (State.byte t) (State.reg l State.RDI) in
   strict out /\ forall j, (j < 8)%nat -> represents_point full (point_values out j) (candidate c l B A j)).
Lemma product_ok full : product_correct full.
Proof.
 intros slide c l B A [Code Entry Layout LEntry LCode LLayout Mode Ranges First Tables].
 destruct (D.core_return _ _ _ _ Ed25519Simd.Radix16.Object.assembled_digest_to_radix16_correct
   slide c (proj1 Code) (proj2 Code) Entry Layout) as (n & mid & Run & Ret & Digits).
 exists n, mid; split; [exact Run|split; [exact Ret|]]. intros Pass.
 assert (Bound : signed_digits l).
 { intros r j k [->| ->] J K; [exact (First j k J K)|].
   pose proof (proj1 (Digits j J)) as Small; cbv zeta in Small; rewrite <- (Pass j J) in Small.
   rewrite Forall_forall in Small; apply Small.
   change (In (digit l State.R8 j k) (map (digit l State.R8 j) (seq 0 64))).
   apply in_map, in_seq; lia. }
 destruct (Ed25519Simd.FullLadder.Object.assembled_full_ladder_correct slide l full B A
   LEntry LCode LLayout Mode Ranges Bound Tables) as (m & t & LRun & LRet & Strict & Reps & _).
 exists m, t; split; [exact LRun|split; [exact LRet|]]. cbv zeta; split; [exact Strict|].
 intros j J; specialize (Reps j J).
 assert (Value : number 16 (D.signed_digits (State.byte mid) (State.reg c State.RDI) j) =
   lane_input (ByteRanges.buffer_words (State.byte c) (State.reg c State.RSI)) j mod L)
   by exact (proj2 (Digits j J)).
 unfold candidate, challenge, first_digits; rewrite <- Value, <- (Pass j J). exact Reps.
Qed.
