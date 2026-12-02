(* The nested pow2 call fetches from its symbol and reads its two input rows,
   its output rows and its private stack through the return slot. *)
From Ed25519Simd.Pow2 Require Audit ObjectBytes.
From Ed25519Simd.VerifyBatch Require DecoderPower.

Definition permissions pol bias e:=Ed25519Simd.Pow2.Audit.permissions
 (DecoderPower.locations pol bias e) Ed25519Simd.Pow2.ObjectBytes.symbol_bytes.
