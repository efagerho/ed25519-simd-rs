# Eight-lane SHA-512 challenge

The release theorem `assembled_sha512_challenge_correct` proves that the linked
routine returns to its caller with all eight SHA-512 digests in memory. For
lane `j < 8` and byte `i < 64`, the byte at
`out + 64*(i/8) + 8*j + i%8` equals byte `i` of
`SHA-512(R[j] || A[j] || message[j])`. Each lane can have a different
message length. The theorem also gives the final RIP, RSP and all six SysV
callee-saved registers. Every store during this execution is confined to the
private stack or the 512-byte output. Every instruction fetch and data read passes the permissions fixed at entry. [Public contract](coq/Audit.v) ·
[Release theorem](coq/Object.v) · [Core run](coq/Full.v) · [Return state](coq/Returned.v)

## What to audit

1. **Identify the image.** Check the release ELF, the symbol
   `ed25519_simd_sha512_challenge`, and its 832-byte literal table. The
   contract identifies the linked code and constants. Its execution premise
   requires both at the same load bias in the initial machine memory.
   [ELF extraction](audit.py) · [Image and literals](coq/Image.v) · [Assembly](../../../src/sha512.S)
2. **Check the caller's obligations.** RDI points to the digest output, RSI
   and RDX to eight consecutive 32-byte R and public-key encodings, and RCX
   and R8 to eight message pointers and byte lengths. Each slice length is
   below 2⁶³. A zero-length slice requires no message bytes. The literal
   table is 64-byte aligned. The code, literals and nonempty inputs remain
   outside both writable regions. The output also excludes the caller's
   return slot. Check that these extents, disjointness conditions and the
   physical digest byte order agree with the caller. [Placement](coq/Frame.v) ·
   [Read, write and execute permissions](coq/CallFrame.v) · [Digest layout](coq/Output.v) · [Batch caller](../../../src/wide/avx512ifma/verify_batch.S)
3. **Check the meaning of the conclusion.** A single `Access.run` fetches the
   instructions from memory, executes internal calls and branches, and
   returns to the address read from the entry stack. The proof bounds the
   loop by the last block of the longest lane. Each iteration forms the
   padded block, executes all 80 rounds and the feed-forward, and publishes
   the digest for each finishing lane. Later iterations preserve those
   output bytes. The run fetches only from the linked symbol. Reads are
   confined to the literal table, R and public-key arrays, message descriptors
   and their original slices, and the stack frame including the return slots.
   The digest destination is write-only. Each masked message load checks the
   active lanes. Within compression, the narrower read policy permits the 80
   constant qwords and the 704 bytes of saved chaining words and length metadata. [Compression footprint](coq/CompressBlock.v) · [First block](coq/FirstBlock.v) ·
   [Row loader](coq/RowLoader.v) · [Compression](coq/Stream.v) ·
   [Publication](coq/Published.v) · [Next block](coq/NextBlock.v)
4. **Check the shared definitions.** The mathematical reference maps a byte
   string to the FIPS 180-4 digest. Its padding, constants and output order
   and the core's x86 instruction and memory semantics are the reference
   an auditor should compare with the standards. [SHA-512 specification](../../sha512/README.md) ·
   [Shared machine trust surface](../../README.md#shared-audit-surface)

The batch proof also uses a grouped SHA evaluator to construct its older
post-hash cursor and ordered store log. Its separate certificate is
`component_checks`. The standalone SHA return theorem above uses the core
for the entire execution. [Grouped execution](coq/Execution.v) ·
[Write log](coq/Writes.v) · [Batch audit surface](../verify_batch/README.md)

## Reproduce the certificate

With the shared Coq libraries built, run this against the intended release ELF
using a fresh output directory.

```sh
python3 -B verification/crate/sha512_challenge/audit.py "$ELF" --output "$AUDIT"
python3 -B verification/crate/sha512_challenge/mutations.py "$ELF" --audit "$AUDIT"
```

The audit checks the public declaration against its expected type, runs
`coqchk`, and requires `Print Assumptions` to report a closed theorem.
On an AVX-512F/BW host, add `--native` to compare rotates, ternary
instructions and byte shuffles with hardware. CI checks that each altered
ELF fails a public image equality. Replacing the first instruction with RET also falsifies the execution field
on a valid call. The returned lane-zero digest is wrong. Other probes expose
incorrect branches, stores and forbidden reads.
[Early-return counterexample](coq/EarlyReturnMutant.v) · [Hardware probes](probes.py) · [Mutation checks](mutations.py)
