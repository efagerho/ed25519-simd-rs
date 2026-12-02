# Production batch verification

Rust calls `ed25519_simd_verify_batch`. It screens the public key and R of each row before hashing. For a rejected row it redirects the signature pointer in Rust’s temporary descriptor array to 64 bytes of FF. The kernel’s existing `S < L` check then disables that lane. Every admitted row retains its original R, key and message bytes. The two linked admission symbols, their branch and call targets, the signature-pointer store and the sentinel bytes are checked using the x86 encoder. [Rust caller](../../../src/verifier/driver.rs) · [Admission assembly](../../../src/wide/avx512ifma/verify_batch.S) · [Image check](coq/AdmissionImage.v)

**`Production.assembled_verify_batch_correct`** starts at the symbol Rust calls. For every batch length it proves a finite core execution through RET with every instruction fetch, data read and store checked. Each byte at the output index given by an original descriptor equals the SIMD-0376 verdict on that descriptor’s original key, R, S and message. The empty entry returns without writing memory. For a nonempty batch, the proof checks fetches and reads through both classifier calls and every row, proves the resulting descriptor contents, and derives the kernel’s ABI from the original placement. The kernel continues on that same physical state. Its read permissions cover the scalar and point checks, table construction, hash, scorer, scatter, and caller frame for every window. [Permissions on original inputs](coq/AdmissionAccess.v) · [Kernel read permissions](coq/BatchAccess.v) · [Public statement](coq/EntryContract.v) · [Proof](coq/Production.v) · [Wrapper execution](coq/AdmissionHandoff.v) · [Original input bytes](coq/AdmissionInputs.v) · [Policy equivalence](../../ed25519/Simd0376.v)

**`Object.cofactored_kernel_correct`** proves a finite core execution from the inner cofactored kernel entry through return, for arbitrary batch lengths, descriptor permutations and initial output bytes. The caller conditions and execution details below describe this kernel. [Kernel theorem](coq/Object.v) · [Caller conditions and result](coq/Audit.v)

## What to audit

1. **Release and ABI.** Match the Rust entry symbol and six SysV arguments to the audited ELF. Check the 40-byte descriptor layout, the four original byte strings consumed by `read_input`, and the fifth word giving the output index. Check that the code and constants are mapped at the stated load bias. [Rust dispatch](../../../src/verifier/driver.rs) · [Rust descriptor](../../../src/batch.rs) · [Descriptor decoding](coq/Policy.v) · [Linked images](coq/LoadedImage.v)
2. **Caller conditions.** For a nonempty batch, Rust lends the admission loop a mutable descriptor array and immutable key, signature and message slices. Check their extents against the wrapper stack and check that the array and the return slot are disjoint. The inner kernel receives the screened descriptors as read-only input. Check the 64-byte-aligned scratch buffer, the 16 KiB below RSP, the return slot and the output allocation against the Rust caller. The output indices are distinct and in range. Check the 64-byte alignment of the image load bias and the SHA limit of fewer than 2⁶³ message bytes per Rust slice. The proof derives SHA and ladder placement from the caller ranges, linked images, and the registers and key-table pointers reached in each window. [Entry layout](coq/AdmissionKernel.v) · [Kernel layout](coq/Audit.v) · [Memory layout](coq/Return.v) · [SHA placement](coq/HashLayout.v) · [Ladder placement](coq/LadderNative.v)
3. **Signature meaning and tables.** Check that SIMD-0376 requires canonical A and R, excludes small-order points, and bounds S below L. Check the byte order of S and the SHA-512 challenge and the cofactored group equation. The fixed-base table certificate covers 273 signed multiples, and the fallback table certificate covers all 17 identity entries. [Signature formulas](../../ed25519/README.md) · [Digest byte order](coq/Digest.v) · [Table certificates](coq/TableCertificate.v)
4. **Execution and effects.** Check the single `Access.run` from the outer entry to RET. Its permission set is fixed by the initial Rust arguments, linked images and sentinel. A rejected descriptor can point only to that 64-byte sentinel. The kernel’s message bounds still come from the original descriptors. RSP advances by eight, the SysV saved registers are restored and the return address is read from the original stack. Every nested store must pass the store policy. The empty path preserves every byte. Batches rejected before hashing also have narrower read and execute bounds. [Public contract](coq/EntryContract.v) · [Permissions](coq/AdmissionAccess.v) · [Empty call](coq/AdmissionEmpty.v) · [Early rejection](coq/CoreMachine.v)

The one-row caller fixture loads the actual code and both static tables, supplies three disjoint slices with arbitrary contents, discharges the public ABI assumptions and applies the release theorem to the original row. [Nonempty caller](tests/CallerFixture.v)

When every original row fails at least one of the three checks (canonical S, decodable key, decodable R), the entry must write zero at every original output index. The same public theorem bounds fetches and reads across every window, including the final padded one. In addition to the scalar-only footprint, the decoder may fetch from its symbol, the field helper and `pow2`. Its readable ranges cover the 32-byte key and R encodings, the first 3,584 scratch bytes, 4,096 bytes below the caller’s stack pointer through its return slot, and two literal ranges. [Caller-relative permissions](coq/Screened.v) · [Entry-to-return corollary](coq/CoreMachine.v) · [Nine-row example and boundary checks](tests/ScreenedInputs.v)

## How the proof reaches the verdict

The nonempty entry reaches the loop header after 15 instructions with data reads disabled. The first window and every back edge use the same staging theorem from that header. A full window takes 46 instructions and may read eight descriptors and the saved table pointer. A short window takes 132 instructions and may also read the private 320-byte copy where it repeats the last live descriptor. Both paths fetch exclusively from the policy entry symbol through the call to preparation. The scalar and decoder returns determine which lanes survive. A rejected window writes zero at each live output index. After scalar or decoder rejection, the common preparation epilogue reads its five saved registers and return slot. The dispatch to scatter reads no data, and scatter and the batch exit resume on the same core state. A surviving window builds the signed key tables and enters SHA-512. [Window induction](coq/BatchRun.v) · [Entry prologue](coq/ChunkBegin.v) · [Prologue instructions](coq/PrologueNative.v) · [Input staging](coq/ChunkStaging.v) · [Staging block](coq/StageNative.v) · [Staging read controls](tests/StageReads.v) · [Scalar rejection](coq/RejectNative.v) · [Rejection return](coq/RejectedPath.v) · [Point decoder](coq/DecoderCore.v) · [Preparation and table return](coq/ReadyCore.v)

From the preparation entry through the return of the S checker, the data-read permission covers the staged signature-pointer row, the scalar pointer table and return slot, the order constant, and bytes 32 through 63 of each signature in the current window. A partial window repeats its last live signature pointer. The test executes the linked preparation path and denies individual bytes of the vector operands. [Scalar call](coq/ScalarCall.v) · [Call site](coq/ScalarNative.v) · [Permissions](coq/ScalarAccess.v) · [Read controls](tests/ScalarReads.v)

If any S is canonical, the next 88 instructions copy the eight public-key and R encodings and call the decoder. Their only readable data are the 128-byte pointer table in the batch frame and the first 32 bytes at each of its key and signature pointers. The proof reads the pointer values from the reached machine state on every iteration. A partial window can repeat a pointer. [Copy loop](coq/CopyNative.v) · [Permissions](coq/EncodingAccess.v) · [Linked copy controls](tests/EncodingReads.v)

When any S is canonical, `FinishSetup.to_finish` gives one fetch- and read-checked run from the scalar return to the decoder's call of the key's coordinate finish. It copies both encodings, transposes and unpacks the eight keys, squares Y and computes u = Y² − 1, v = dY² + 1 and uv in every lane, does the same for the eight R encodings, and calls the linked `pow2` symbol once for both. The same setup theorem applies to the keys and to each R. [Composed setup](coq/FinishSetup.v) · [Setup subroutine](coq/SetupNative.v) · [Decoder prologue and pow2 call](coq/PairSetupNative.v) · [Input loads](coq/DecoderInputAccess.v)

Each setup reads the staged encoding, two permutation tables, field constants, its saved Y, numerator and denominator rows, and nested return slots. Both setups reuse the same proof of the five limb loads and the field product. The linked tests deny individual bytes of the literals, both R operand rows, a return address and the call to `pow2`. [Setup permissions](coq/DecoderSetupAccess.v) · [Setup proof](coq/SetupNative.v) · [Kernel calls](coq/DecoderCalls.v) · [Shared product proof](../decompress_r/coq/ProductAccess.v) · [Linked controls](tests/EncodingReads.v)

Within `pow2`, every fetch stays in its linked symbol and every operand read stays in the two input buffers, output buffer or private stack through the return slot. At the physical return, the powers in memory correspond to the original keys and R encodings. The next decoder instruction broadcasts eight bytes from the relocated field-helper literal. [Nested call and return](coq/PairSetupNative.v) · [Permissions](coq/PowerReturn.v) · [Linked literal test](tests/DecoderY.v)

`DecoderCore.screen` gives one fetch- and read-checked run from the scalar return through the six caller instructions after the decoder returns. Bit *j* of R15 is set exactly when the original key in lane *j* decodes, bit *j* of the stored R-valid byte exactly when the original R decodes, and bit *j* of R14 exactly when all three checks pass. The proof uses the same finish theorem for both inputs. It checks the root test, candidate and corrected roots, masked loads, sign handling, extended-coordinate stores, and return slots. The six caller instructions combine the two mask bytes with the scalar mask and branch on the result without reading data memory. [Composed run](coq/DecoderCore.v) · [Both finishes and the branch](coq/FinishPair.v) · [Finish permissions](coq/DecoderFinishCore.v) · [Read regions](coq/DecoderCoordinateAccess.v) · [Eight-lane and denied-byte tests](tests/RootReads.v)

The key and R share one finish theorem and one coordinate theorem. For each lane that decodes to an Edwards point, the four output rows represent that point with Z = 1. The theorem also identifies the original Y bits and bounds every output limb. The state at the key's finish call records which encoded bytes and exponentiation results were supplied. [Finish theorem](coq/FinishNative.v) · [Coordinate theorem](coq/FinishPair.v) · [Output rows](coq/DecodedRows.v) · [Finish inputs](coq/FinishEntry.v)

When at least one lane survives scalar and point screening, the next four instructions call the key-table builder. These instructions and the builder’s first 91 instructions read no data. In the resulting physical memory the zero-digit entry for every lane contains the cached identity, including when the incoming table bytes were nonzero. From that state through RET the proof checks every field pass, packing step, nested cached addition and register restore. [Caller proof](coq/WindowNative.v) · [Builder contract](../key_table/coq/Audit.v) · [Entry and denied-access tests](../key_table/coq/EntryTests.v)

After table construction returns, the caller takes 20 instructions to publish the eight table pointers and eligibility bytes and return from common preparation. The only readable data are the 16-byte lane-offset table and the 48 bytes containing five saved registers and the return word. [Publication proof](coq/PublishNative.v) · [Operand permissions](coq/PublishAccess.v) · [Linked controls](tests/UnwindReads.v)

The 12 instructions that call SHA-512 may read the eight eligibility bytes and the staged message lengths. A disabled lane can have its length bytes withheld. For a live ZIP-215 window, the proof joins publication, the SHA call, scoring and scatter into one checked run from the key-table return to the next window or the caller. [Dispatch block](coq/DispatchNative.v) · [Dispatch permissions](coq/DispatchAccess.v) · [Execution through the window decision](coq/WindowNative.v) · [Call-site and masked-length controls](tests/HashHandoff.v)

The SHA call fetches from its linked symbol. Its data permissions cover the SHA constants, the two staged encoding arrays, the pointer and length arrays, the private frame through its return slot, and the original message slices for eligible lanes in this window. Padded lanes use the last live descriptor. The same instruction count and final CPU satisfy these permissions for any mask that agrees with mathematical eligibility. [SHA call](coq/HashNative.v) · [Caller permissions](coq/HashAccess.v) · [Masked-load controls](tests/HashReads.v)

The 15 caller instructions between the SHA return and the scorer read three fields from the batch frame. These are the eight eligibility bytes, the R-valid byte and the eight-byte base-table pointer. The scorer consumes the challenge bytes in the physical SHA return state. [Argument block](coq/ScoreArgsNative.v) · [Argument reads](coq/ScoreArgumentAccess.v) · [Linked call-site tests](tests/HashHandoff.v)

From candidate entry through its return, each instruction fetch must belong to one of eight linked symbols. Every operand read must fit in the original batch stack, scratch, fixed-base table or identity table. The wrapper loads three pointers from its input record. Withholding the last byte of any slot stops the corresponding call. [Candidate proof](coq/CandidateNative.v) · [Candidate permissions](coq/CandidateAccess.v) · [Call-site controls](tests/CandidateReads.v)

The ladder runs all 32 digit pairs and produces the reduced representation of [S]B − [k]A for eligible lanes. From entry to the scatter tail call, the ZIP-215 scorer checks every fetch and data read under one permission set. It consumes the torsion result in RAX and restores the six saved registers from the stack. Withholding the last byte of any saved register prevents the tail call. [Ladder call](coq/LadderNative.v) · [Scorer proof](coq/ScoreNative.v) · [Scorer permissions](coq/ScoreAccess.v) · [Stack and mask controls](tests/ScorerMasks.v)

ZIP-215 intersects the torsion mask with the eligible lanes. The scorer passes the resulting mask to scatter. Scatter fetches from its 58-byte symbol. Its only readable data are the 80-byte metadata record and the eight-byte return slot. The loop comparison bounds the indexed loads on both success and error paths. [Scatter proof](coq/ScatterNative.v) · [Read-permission controls](tests/ScatterReads.v)

`WindowNative.live_window` proves one fetch- and read-checked execution from the key-table call through publication, SHA, scorer setup, the scorer, scatter and the window decision. An intermediate window reaches the next window at entry offset 56. A final window restores the saved registers and returns to the caller. [Composed execution](coq/WindowNative.v) · [Exit proof](coq/ExitNative.v) · [Linked exit controls](tests/ExitReads.v)

The proof protects earlier output positions across staging and follows the final epilogue to the caller. [SHA return](coq/HashNative.v) · [Ladder](coq/LadderNative.v) · [ZIP-215 check](coq/ScoreNative.v) · [Scorer epilogue](coq/ScorerNative.v) · [Publication and return](coq/WindowNative.v)

## Replay

Use an unstripped release ELF containing the SIMD-0376 entry, its cofactored batch callee and the two Rust read-only tables. CI links this fixture from the production assembly and uses the
same ELF for all three immediate dependencies. [Link command](../../../.github/workflows/ci.yml) · [Audit targets](../../../.github/verification.mk)

```sh
python3 -B verification/crate/verify_batch/audit.py "$RELEASE_ELF" \
  --output /tmp/verify-batch-audit --dependencies "$CALLEE_AUDITS"
python3 -B verification/crate/verify_batch/mutations.py "$RELEASE_ELF" \
  --audit /tmp/verify-batch-audit
```

Use a fresh output directory. The audit checks the ELF digest of the component
evidence, re-extracts symbols, recompiles the component proof sources and checks
the fully qualified theorem type. Inspect `manifest.json`, `VerifyBatch/Checked.v`,
the assumption reports in `assumptions.txt` and the exit status of `coqchk`.
The recorded command enables Coq's bytecode reducer for the finite table
calculation and checks the full dependency closure. To replay with ordinary
kernel reduction, run the recorded command in the audit directory with
`-bytecode-compiler no`.

The positive control supplies a single row with S equal to 2²⁵⁶ − 1 and
initializes the output to 1. The entry rejects it, overwrites the
output with 0 and returns to the caller. The control checks the saved registers
and each store address. Its mathematical verdict uses the original physical input and the returned byte. The output buffer is write-only. Withholding the last byte of S prevents a return. [Single-row execution](tests/RejectedBatch.v) · [Core execution](tests/CoreReject.v)

A nine-row control sends the first eight rows to output indices 1 through 8
and the padded tail to index 0. It checks intermediate bytes,
final bytes, and the addresses written during the tail. It runs with the public fetch and read permissions and nine write-only output bytes. The ninth descriptor points to a separate signature. Withholding its last S byte prevents the return. Shortening the
descriptor stride from 320 to 280 bytes makes the public theorem fail.
[Two-chunk execution](tests/TwoChunks.v) · [Damaged stride](tests/NextDescriptor.v) · [Linked mutations](mutations.py)

A decoder control runs the decoder from its transposed input words through the
five stores of Y. One lane encodes 2 and the other seven encode p + 1 with
the sign bit set. It checks the sign mask and reads each unreduced value back
from scratch. [Decoder execution](tests/DecoderY.v)

The mutation checks change copies of the linked code and separately reverse
the public acceptance condition with the original machine bytes intact. A
corrupted identity-table limb falsifies the kernel’s static-table claim and prevents the production theorem from compiling.
Redirecting a prologue spill to the caller's return address falsifies the
nonempty entry's confinement claim for every caller satisfying the original
memory placement and code mapping. A concrete execution also writes eight
zero bytes over eight zero bytes.
Changing one shuffle immediate still reaches the preparation call, but all eight
key slots contain message pointers on a concrete core execution.
[Return-slot counterexample](tests/ReturnSlot.v) · [Transpose counterexample](tests/Transpose.v)
