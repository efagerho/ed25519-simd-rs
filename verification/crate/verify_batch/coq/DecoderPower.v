(* Where pow2 reads both uv rows and writes both powers, and where it returns. *)
From Coq Require Import List ZArith.
From Machine Require Import sym.regions.FlatMemory.
From Ed25519Simd.Decode Require PowAddress.
From Ed25519Simd.Pow2 Require ObjectBytes.
From Ed25519Simd.VerifyBatch Require Import Return LoadedImage KeySquare.
Import ListNotations. Local Open Scope Z_scope.

Definition power bias:=bias+PowAddress.address.
Definition return_pc bias:=base bias+126.
Definition regions pol e (r:nat):=match r with
 | 1%nat=>scratch e+1984 | 2%nat=>scratch e+3264
 | 3%nat=>link_slot pol e+8 | 4%nat=>link_slot pol e-1928 | _=>0 end.
Definition locations pol bias e:=Placement (regions pol e) (power bias) (return_pc bias).
Definition size:=Z.of_nat(length Pow2.ObjectBytes.symbol_bytes).
Lemma power_in pol : In (PowAddress.address,Pow2.ObjectBytes.symbol_bytes) (children pol).
Proof. apply in_or_app;left;do 6 right;left;reflexivity. Qed.
