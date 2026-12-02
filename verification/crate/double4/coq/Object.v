From Coq Require Import ZArith List.
From Machine Require sym.regions.RegionRun.
From Ed25519Simd.Double4 Require Import Program.
From Ed25519Simd.Double4 Require Audit Native ObjectBytes.

Definition object_bytes := ObjectBytes.symbol_bytes.

Lemma native_sites : RegionRun.certificate double4_program object_bytes.
Proof. split;vm_compute;reflexivity. Qed.

Lemma native_stack : List.forallb RegionRun.keeps_stack (RegionRun.sites double4_program)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem assembled_double4_correct : Audit.double4_contract object_bytes.
Proof.
 constructor.
 - vm_compute; reflexivity.
 - apply (Native.certified double4_program); [exact native_sites|exact native_stack|apply Native.region_result].
Qed.
Print Assumptions assembled_double4_correct.
