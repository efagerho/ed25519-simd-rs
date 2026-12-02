(* Linked addresses of the common preparation and of the scalar check. *)
From Ed25519Simd.PrepareChunk Require CommonBytes.
From Ed25519Simd.SignatureScalar Require ObjectBytes.

Definition common := CommonBytes.address.
Definition scalar := SignatureScalar.ObjectBytes.address.
