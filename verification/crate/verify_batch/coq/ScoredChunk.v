(* What the output byte of each live descriptor of a window means. *)
From Coq Require Import List ZArith Bool Lia.
From Machine.core.theory Require ByteRanges.
From Ed25519Simd.VerifyBatch Require Import Policy Return LoadedImage.
Local Open Scope Z_scope.

From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition outputs pol e (m:ByteRanges.bytes):=forall j,(j<Nat.min (BatchWindow.remaining e) 8)%nat ->
 exists valid:bool,m(output e+Z.of_nat(Scatter.position e (BatchWindow.first+j)))=Z.b2z valid /\
 (valid=true <-> signature_accepts pol (read_input (State.byte e) (State.reg e State.RDI) (BatchWindow.first+j))).
End Iteration.
