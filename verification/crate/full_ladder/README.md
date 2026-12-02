# Full public double-scalar ladder

**`Object.assembled_full_ladder_correct`** proves that calling
`ed25519_simd_mul_s_base_minus_k_public` returns **[s]B − [k]A** in each
of eight lanes. Its statement starts with the caller’s x86 registers,
opmasks and byte memory. One guarded run executes the prologue, all 32
digit pairs and the final RET. The theorem gives the result at the
original output pointer and restores RSP and the SysV callee-saved
registers. [Public statement](coq/Audit.v) · [Theorem](coq/Object.v)

## What to audit

1. Check the ABI and input meaning. Each scalar comes from 64 signed radix-16
   digits in its lane. The pointer array identifies the eight projective key
   tables. The affine table represents signed multiples of B. Check the
   digit order, bounds, table layouts and sign on k against the caller.
   [Digit and table definitions](coq/Operands.v) · [Group equation](../../curve25519/group/DoubleScalar.v) ·
   [Batch call](../verify_batch/coq/LadderNative.v)
2. Check `texts`, `placement`, `permissions` and `store_policy`.
   Fetches must stay in the five linked symbols. Operands may read the
   1,280-byte accumulator, the stack including the caller’s return slot,
   the digit buffers, pointer array and named tables. Only the accumulator
   and the 5,032 bytes below entry RSP are writable. The accumulator and
   the staging buffer are 64-byte aligned (`arena`): the seed and stage code
   use aligned moves on them, whereas the ladder step's own contract does
   not ask for it. Each staging call
   further restricts its reads to the selected digits and rows. One lemma derives each round’s staging placement from the entry ranges and signed-digit bounds.
   The round proof checks the linked block offsets and both call targets. The countdown induction takes that one-round theorem as its premise. [Loop layout](coq/LoopLayout.v) · [Round](coq/RoundNative.v) · [Induction](coq/LoopNative.v)
   [Memory contract](coq/Audit.v) · [Round placement](coq/StageCall.v) · [Staging](../stage_round/README.md) ·
   [Shared machine and memory assumptions](../../README.md#shared-audit-surface)
3. Check the decoded result. All four coordinates satisfy the reduced limb
   bounds. In extended mode the stored T represents the Edwards T coordinate.
   XYZ mode returns the group result in X, Y and Z and writes all five T
   limbs as zero. The same theorem supplies the production batch proof
   with those coordinates from the returning state. [Call proof](coq/NativeLadder.v) ·
   [Point representation](../../curve25519/group/Representation.v)

## Replay

Build a release ELF with the `asm` feature and the AVX-512 target flags
in the [crate guide](../README.md#build-and-audit). From the repository
root, run the following command with that ELF.

```sh
python3 -B verification/crate/full_ladder/audit.py "$elf" --output ./full-ladder-audit
```

Compare the five linked symbol addresses and byte digests in
`manifest.json` with the release. The job checks the theorem's expected
type, closed assumptions and transitive dependencies with `coqchk`.
Negative controls change the pair index, T flag stack slot, frame size
and seed carry fold.
