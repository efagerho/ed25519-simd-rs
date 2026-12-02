# Eight-lane chunk preparation

Audit `assembled_prepare_chunk_correct` for the inner cofactored kernel after the outer entry has screened the original point encodings. A chunk is ready exactly when at least one signature has
`S < L`, a decodable public key and a decodable R. If the
three masks have an empty intersection, preparation skips table construction. [Public contract](coq/Audit.v) ·
[Proof](coq/Object.v)

On success, each lane retains the original key and R bytes, and its signed
digits reconstruct S for a canonical scalar or are all zero otherwise.
The low and high decoder mask bytes correspond to keys and R respectively.
The theorem preserves the raw Y limbs needed to check noncanonical R encodings.
All eight computed tables have initialized, bounded rows. For a decodable
key, the selected table contains its signed Edwards multiples from −8 to +8.
For an undecodable key, the selected pointer equals the caller's fallback
pointer. Every eligibility byte is exactly zero or one. A rejected chunk
exposes only its return status. [Output predicates](coq/Composition.v) ·
[Return paths](coq/Dispatch.v)

## What to audit

1. Check the symbol extent and rel32 call targets against the release ELF.
   The common extent includes all eight little-endian offsets used by the
   masked table-pointer addition. The modeled loop advances the pointer row
   by eight bytes and the destination by 32 bytes per lane. Check the branches,
   merged mask and byte expansion against the native
   instructions. [Block encoding](coq/Caller.v) · [Assembly](../../../src/wide/avx512ifma/prepare_chunk.S)
2. Follow one lane from the two pointer rows to its scalar bytes at
   signature + 32, the paired decoder inputs, and the selected table. Check
   the split of the decoder output into consecutive A and R points and the
   unchanged R rows across the key-table call. [Input staging](coq/Staging.v) ·
   [Callee composition](coq/Composition.v)
3. Check the boundary between the block model and hardware. The theorem
   binds complete wrapper bytes and interprets the wrapper's copies, calls,
   metadata stores and control flow as grouped operations. For the signature-scalar
   call, check the pointer-vector store at offset 43 and the call at offset 60.
   The proof runs the wrapper from its first byte through that call on the
   core machine, with every fetch, read and store permission-checked, and
   composes the checker's core contract. The scalar checker returns to
   offset 65 with the call-site RSP restored; only the saved registers, the
   pointer spill, the return word and the digit rows change. The decoder and table builder use
   their existing coordinate and table-write projections. The Rust-facing batch theorem follows preparation on one physical memory
   and stack, including early rejection, paired decoding, all eight key
   tables and publication of their pointers. It checks the operand accesses
   in each callee and carries the callee’s returned state into its caller.
   [Scalar call](coq/ScalarEntry.v) · [Preparation execution](../verify_batch/coq/DecoderCore.v) · [Publication](../verify_batch/coq/ReadyCore.v) ·
   [Production contract](../verify_batch/coq/EntryContract.v) · [Shared assumptions](../../README.md#shared-audit-surface) ·
   [Decoder contract](../decompress_r/README.md) · [Table contract](../key_table/README.md)
4. Check Rust's pointer lifetimes, feature requirements, and scratch size
   and alignment. Match the batch caller's offsets to the preparation ABI. The contract allows repeated read-only
   inputs. The outputs and stack occupy separate writable regions, and the
   caller supplies a readable identity table. The batch assembly discards both
   outputs after rejection. [Scratch allocation](../../../src/wide/avx512ifma/prepare.rs) ·
   [Batch caller](../../../src/wide/avx512ifma/verify_batch.S) ·
   [Native differential tests](../../../src/wide/avx512ifma/tests/prepare_chunk.rs)

Run the audit against the linked ZIP-215 executable. CI uses the `prepare-chunk-mutations` target to
replay same-ELF callee evidence, check the public theorem with `coqchk`, and
recompile it against damaged copies of the binary. [Audit driver](audit.py) ·
[Mutation checks](mutations.py) · [CI targets](../../../.github/verification.mk)
