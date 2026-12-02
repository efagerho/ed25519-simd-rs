From Coq Require Import List ZArith Lia.
From Ed25519Simd.SignatureScalar Require Import Program Audit ObjectBytes OrderBytes.
From Ed25519Simd.SignatureScalar Require Digits CoreReturn.

Theorem assembled_signature_scalar_correct :
 signature_scalar_contract ObjectBytes.address ObjectBytes.symbol_bytes OrderBytes.address OrderBytes.symbol_bytes.
Proof.
 constructor.
 - vm_compute;repeat split;reflexivity.
 - vm_compute;split;reflexivity.
 - vm_compute;split;reflexivity.
 - intros j J;destruct (Digits.routed j 0 J ltac:(lia)) as [v [Store _]];now exists v.
 - exact CoreReturn.functional.
Qed.
