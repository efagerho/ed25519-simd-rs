From Coq Require Import List ZArith.
From Machine.core Require State Instr Encode.
From Machine Require Import sym.assembly.IndexedLoad.
From Machine.core.theory Require SymbolicRows SymbolicMasks.
Import ListNotations. Local Open Scope nat_scope.
Module R := SymbolicRows.
Module M := SymbolicMasks.

Definition direct r d := Addr r false (Z.of_nat d).
Definition pair d lo hi :=
 [LoadG 0 (direct 6 (8*lo)); LoadG 1 (direct 6 (8*hi));
  LoadY d (direct 0 0); InsertY d d (direct 1 0) true].
Definition inputs := pair 0 0 2 ++ pair 1 1 3 ++ pair 2 4 6 ++ pair 3 5 7 ++
 [UnpackWords false 4 0 1; UnpackWords false 5 2 3;
  UnpackWords true 6 0 1; UnpackWords true 7 2 3;
  ShuffleWords 8 4 5 136; ShuffleWords 9 6 7 136;
  ShuffleWords 10 4 5 221; ShuffleWords 11 6 7 221].

Definition compare_order (t:Z) :=
 [M.Compare M.BelowU 1 0 8 (M.Rip t); M.Compare M.EqualQ 1 1 9 (M.Rip (t+8));
  M.Compare M.BelowU 2 0 9 (M.Rip (t+8)); M.Union 1 1 2; M.Xor 4 4 4;
  M.Compare M.EqualQ 1 1 10 (M.Reg 4); M.Compare M.EqualQ 1 1 11 (M.Rip (t+24));
  M.Compare M.BelowU 2 0 11 (M.Rip (t+24)); M.Union 1 1 2].
Definition bias_words :=
 [M.MoveImm true 0x8888888888888888; M.Splat 4; M.MoveImm false 1; M.Splat 5] ++
 map (fun i=>M.Add i 0 (8+i) 4) (seq 0 4) ++
 flat_map (fun i=>[M.Compare M.BelowU 2 0 i (M.Reg (8+i)); M.Add (S i) 2 (S i) 5]) (seq 0 3) ++
 map (fun i=>M.Blend i 1 4 i) (seq 0 4).
Lemma sources t : Forall M.source (compare_order t++bias_words).
Proof. unfold compare_order,bias_words;cbn [map flat_map seq app];repeat constructor. Qed.

(* ZMM0..3 hold the four little-endian words of each biased scalar. *)
Definition expand w e o := [R.ShiftQ false 7 w 4; R.And 7 7 5; R.And w w 5;
 R.Sub 7 7 6; R.Sub w w 6; R.Unpack false e w 7; R.Unpack true o w 7].
Definition pair_rows a b c d imm lane := [R.Shuffle 0 a b imm; R.Shuffle 1 c d imm;
 R.Shuffle 2 0 1 0x88; R.Shuffle 3 0 1 0xdd; R.Store lane 2; R.Store (lane+2) 3].
Definition write_digits := [R.Imm false 15%Z; R.Broadcast true 5; R.Imm false 8%Z; R.Broadcast true 6] ++
 expand 0 8 9 ++ expand 1 10 11 ++ expand 2 12 13 ++ expand 3 14 15 ++
 pair_rows 8 10 12 14 0x44 0 ++ pair_rows 9 11 13 15 0x44 1 ++
 pair_rows 8 10 12 14 0xee 4 ++ pair_rows 9 11 13 15 0xee 5.

Definition result_mask := 1.
Definition epilogue := [Instr.KMOVWrk State.RAX result_mask; Instr.VZEROUPPER; Instr.RET].
Definition load_bytes := flat_map Encode.encode inputs.
Definition store_bytes := R.code_bytes write_digits.
Definition tail_bytes := flat_map Encode.encode epilogue.
(* The comparison block follows the input loads. Its RIP-relative operands
   are resolved there. *)
Definition compare_pc pc := (pc+Z.of_nat(length load_bytes))%Z.
Definition block pc t := M.link (compare_pc pc) (compare_order t++bias_words).
Definition image_for ops := option_map (fun mid=>load_bytes ++ mid ++ store_bytes ++ tail_bytes) (M.assemble ops).
Definition image pc t := image_for (block pc t).
