(* The descriptor transpose operates on qwords. A token (row,field) is the
   original source of a qword, independent of its memory contents. *)
From Coq Require Import List ZArith Lia.
From Machine Require Import sym.assembly.IndexedLoad sym.packing.IndexedLoads.
From Machine Require sym.assembly.VectorMoves.
Import ListNotations. Local Open Scope nat_scope.

Definition row r := Addr 3 false (40*Z.of_nat r)%Z.
Definition transpose :=
 [LoadY 0 (row 0);LoadY 1 (row 1);LoadY 2 (row 4);LoadY 3 (row 5);
  InsertY 0 0 (row 2) true;InsertY 1 1 (row 3) true;
  InsertY 2 2 (row 6) true;InsertY 3 3 (row 7) true;
  UnpackWords false 4 0 1;UnpackWords true 5 0 1;
  UnpackWords false 6 2 3;UnpackWords true 7 2 3;
  ShuffleWords 0 4 6 0x88;ShuffleWords 1 5 7 0x88;
  ShuffleWords 2 4 6 0xdd;ShuffleWords 3 5 7 0xdd].
Definition lane_term field j := vec (summary transpose) field j.
Definition field_read j f := Read 8 (Plus (effective G (row j)) (K (8*Z.of_nat f))).
Lemma transpose_reads f j : f<4 -> j<8 -> lane_term f j=field_read j f.
Proof.
 intros F J. do 4 (destruct f as [|f]; [
   do 8 (destruct j as [|j]; [reflexivity|]);lia|]);lia.
Qed.
Definition route_bytes := flat_map IndexedLoad.encode transpose ++
 flat_map (fun f=>VectorMoves.encoding (VectorMoves.Output f 4 (512+64*Z.of_nat f))) (seq 0 4).
