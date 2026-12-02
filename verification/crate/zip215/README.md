# Cofactored post-hash verification

`assembled_zip215_correct` binds three linked symbols to the candidate calculation, torsion check and output scatter. For a lane with decoded R and candidate Q, the equation passes exactly when [8](Q − R) is the identity. Point admission for SIMD-0376 is checked at the batch boundary. [Public contract](coq/Audit.v) · [Theorem](coq/Object.v) · [Batch contract](../verify_batch/README.md)

## What to audit

1. Match the linked call destinations to the digest-to-digits, full ladder and torsion symbols. Check that the ladder requests an extended result with T. [Symbol binding](coq/Binding.v) · [Argument staging](../post_hash/Staging.v)
2. Check that every eligible lane has a decoded R, and that scatter combines its eligibility byte with the torsion bit for the same pair of points. [Mathematical meaning](../../ed25519/Optimized.v) · [Assembly](../../../src/wide/avx512ifma/zip215.S)
3. Check the 80-byte scatter record, its eight input-validity bytes, original output indices and active count against the caller. For every record, including malformed counts and indices, the scatter routine returns through RET, reads only the record and its return slot, and stores only into the RDX bytes at RSI. [Scatter execution](coq/ScatterCore.v) · [Reversed guard](coq/ScatterMutation.v)

Replay the linked check with `verification/crate/zip215/audit.py ELF --output DIR --dependencies CALLEE_AUDITS`. The verifier and its dependencies must come from the same unstripped ELF.
