From Coq Require Import ZArith List.
From Machine Require sym.regions.RegionRun.
From Ed25519Simd.Scalar Require Import Program.
From Ed25519Simd.Scalar Require Audit Native ObjectBytes.

Definition object_bytes := ObjectBytes.symbol_bytes.

Theorem assembled_scalar_correct : Audit.scalar_contract object_bytes.
Proof.
 constructor.
 - vm_compute; reflexivity.
 - apply Native.certified; [split;vm_compute;reflexivity|vm_compute;reflexivity|apply Native.region_result].
Qed.
Print Assumptions assembled_scalar_correct.
