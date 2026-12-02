From Curve25519.group Require Import PointDecoding.
From Coq Require Import List ZArith Lia.
From Curve25519.group Require Import Affine PrimeField Decompression.
From Ed25519Simd.VerifyBatch Require Import Policy Return.
From Ed25519Simd.VerifyBatch Require BatchDecode.
Local Open Scope Z_scope.

(* Invalid lanes select the read-only identity table. For every decodable
   key the original compressed bytes determine the point uniquely. *)
Definition decoded w := match decode_point w with Some P => P | None => identity end.
Lemma choice w : decodes w (decoded w) \/ ((forall P, ~decodes w P) /\ decoded w=identity).
Proof.
 unfold decoded; destruct (decode_point w) as [P|] eqn:D.
 - left; now apply decode_point_iff.
 - right; split; [intros P H; apply decode_point_iff in H; congruence|reflexivity].
Qed.
From Ed25519Simd.VerifyBatch Require BatchWindow.
Section Iteration.
Context `{iteration:BatchWindow.t}.
Definition key e j:=decoded (BatchDecode.original_encoding false e j).
End Iteration.
