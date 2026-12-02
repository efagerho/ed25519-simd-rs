(* The rest of each coordinate finish: its fetch and read permissions. *)
From Coq Require Import ZArith.
From Ed25519Simd.VerifyBatch Require BatchDecode KeySquare DecoderFinish DecoderCoordinateAccess.
Local Open Scope Z_scope.

Definition permissions (pol:Ed25519.Equations.policy) bias (e:State.state) (sig:bool):=
 DecoderCoordinateAccess.permissions bias (BatchDecode.point e sig)
 (KeySquare.link_slot pol e+8+DecoderFinish.power_offset sig) (KeySquare.link_slot pol e).
