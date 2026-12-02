From Coq Require Import List ZArith.
From Machine Require Import sym.regions.Blocks sym.regions.RegionRun.
From Ed25519Simd.Point Require Import DoublePath AddPath Frame Concrete Audit Native.

Lemma certified k : certificate (body k) (image (body k)) /\ forallb keeps_stack (sites (body k))=true.
Proof. destruct k;(split;[split|]);vm_compute;reflexivity. Qed.

Theorem assembled_deferred_point_correct : deferred_point_contract.
Proof.
 constructor;[apply double_image|apply add_image|apply concrete_correct|].
 intro k;apply native;apply certified.
Qed.
