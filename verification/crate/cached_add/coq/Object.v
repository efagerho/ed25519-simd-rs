From Coq Require Import ZArith List.
From Machine Require sym.regions.RegionRun.
From Ed25519Simd.CachedAdd Require Import Program.
From Ed25519Simd.CachedAdd Require Audit Native ObjectBytes.

Definition object_bytes := ObjectBytes.symbol_bytes.

Lemma native_sites : RegionRun.certificate add_cached_program object_bytes.
Proof. split;vm_compute;reflexivity. Qed.

Lemma native_stack : List.forallb RegionRun.keeps_stack (RegionRun.sites add_cached_program)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem assembled_cached_add_correct : Audit.cached_add_contract object_bytes.
Proof.
 constructor.
 - vm_compute; reflexivity.
 - apply (Native.certified add_cached_program); [exact native_sites|exact native_stack|apply Native.region_result].
Qed.
Print Assumptions assembled_cached_add_correct.
