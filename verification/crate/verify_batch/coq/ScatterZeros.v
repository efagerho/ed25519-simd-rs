From Coq Require Import List ZArith Bool Lia.
From Machine Require Import sym.assembly.Instructions sym.cursors.WordSemantics sym.regions.WordBounds sym.cursors.LinkedCalls
 sym.cursors.ScalarBytes sym.cursors.MappedFetch sym.cursors.InstructionRoute sym.cursors.StoreInstructions
 sym.regions.FlatMemory sym.regions.ByteMemory sym.regions.MemoryGeometry core.theory.WriteTrace.
From Ed25519Simd.VerifyBatch Require ScatterValues.
Import ListNotations. Local Open Scope Z_scope.

Definition fetch_at:=ScatterValues.fetch_at.
Definition indices:=ScatterValues.indices.

Lemma rejected flags j:ScatterValues.verdict flags 0 j=0.
Proof.
 assert (R:ScatterValues.remaining 0 j=0) by (induction j;[reflexivity|cbn [ScatterValues.remaining];now rewrite IHj]).
 unfold ScatterValues.verdict;rewrite R,Z.land_0_r;reflexivity.
Qed.

