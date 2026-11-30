From Coq Require Import ZArith List.
From Machine Require sym.regions.RegionRun.
From Ed25519Simd.Pow2 Require Import Program.
From Ed25519Simd.Pow2 Require Audit Native ObjectBytes.

Definition object_bytes := ObjectBytes.symbol_bytes.


Lemma native_sites : RegionRun.certificate pow2_program object_bytes.
Proof. split;vm_compute;reflexivity. Qed.
Lemma native_alignment : List.forallb RegionRun.no_align (RegionRun.sites pow2_program)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem assembled_symbol_correct : Audit.pow2_contract object_bytes.
Proof.
 constructor.
 - vm_compute; reflexivity.
 - apply (Native.certified pow2_program); [exact native_sites|exact native_alignment|apply Native.region_result].
Qed.

Print Assumptions assembled_symbol_correct.
