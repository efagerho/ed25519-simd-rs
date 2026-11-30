# Ed25519 signature rules

`Simd0376.accepts` states the signature rule on the original input bytes. The scalar S is below the group order L. A and R are canonical compressions of Edwards points, both survive multiplication by eight, and [8][S]B equals [8](R + [h]A). The challenge h is the little-endian SHA-512 digest of R, A and the message, reduced modulo L. [Signature rule](Simd0376.v) · [Challenge](Signature.v) · [Base point and equation](Equations.v)

`Simd0376.screened_equation` proves that the cofactored verifier and the two encoded-y checks together imply exactly this rule. The curve-level proof covers both sign choices and derives the two exceptional order-eight y coordinates over the prime field. [Equivalence theorem](Simd0376.v) · [Curve proof](../curve25519/group/PointAdmission.v)

The ladder computes Q = [S]B − [h]A. For decoded inputs, the torsion check on Q − R gives the cofactored equation on the full Edwards group, including mixed-order points. [Decoded signature checks](Optimized.v) · [Torsion formulas](../curve25519/group/Cofactor.v) · [Linked batch proof](../crate/verify_batch/README.md)
