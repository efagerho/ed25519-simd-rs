(* After pow2 the decoder squares the selected power and multiplies by uv.
   These are that phase's fetch and read permissions for either input. *)
From Coq Require Import ZArith.
From Ed25519Simd.VerifyBatch Require BatchDecode KeySquare DecoderFinish DecoderRootAccess.
Local Open Scope Z_scope.

Definition permissions (pol:Ed25519.Equations.policy) bias (e:State.state) (sig:bool):=
 DecoderRootAccess.permissions bias (KeySquare.link_slot pol e+8+DecoderFinish.power_offset sig)
 (BatchDecode.point e sig+960) (KeySquare.link_slot pol e).
