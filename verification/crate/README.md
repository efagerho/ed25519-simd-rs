# Assembly proofs

Each verified routine has one public theorem binding its result to the bytes of its
linked symbol. Start with the routine’s
README for its contract and release audit.

| Routine | What the theorem covers |
| --- | --- |
| [verify_batch/](verify_batch/README.md) | SIMD-0376 verification from Rust’s entry through return, with one verdict for each original descriptor. |
| [zip215/](zip215/README.md) | Post-hash cofactored verification and active-lane output placement. |
| [pow2/](pow2/README.md) | Paired field exponentiation. |
| [double4/](double4/README.md) | Four in-place point doublings. |
| [cached_add/](cached_add/README.md) | Cached point addition with affine or projective inputs and optional T output. |
| [scalar/](scalar/README.md) | Canonical reduction of eight 512-bit inputs modulo the scalar order. |
| [prepare_chunk/](prepare_chunk/README.md) | Pre-hash preparation selects eligible lanes and key tables from eight signatures and preserves the R decode mask. |
| [signature_scalar/](signature_scalar/README.md) | Before hashing, each mask bit tests the input signature scalar against L. Accepted lanes encode the exact input in 64 signed digits and rejected lanes contain zeros. |
| [sha512_challenge/](sha512_challenge/README.md) | Eight independent SHA-512 challenges over R, the public key and the message, written in the scalar reducer's word-major layout. |
| [radix16/](radix16/README.md) | The linked reducer and digest wrapper produce 64 signed digits representing each input modulo the scalar order. |
| [key_table/](key_table/README.md) | Builds one or eight public-key tables. Every signed entry is initialized and bounded, and represents the corresponding Edwards multiple for a valid affine input lane. |
| [stage_round/](stage_round/README.md) | Signed key lookup, base-digit folding and exact limb placement in the 55-row ladder input. |
| [ladder_step/](ladder_step/README.md) | A radix-256 ladder step composed from the verified doubling and cached-addition routines. |
| [deferred_point/](deferred_point/README.md) | Experimental double-scalar ladder using private point entries with folded X/Y limbs, through the final reduced group result. |
| [full_ladder/](full_ladder/README.md) | The complete 32-pair public ladder represents [s]B + [−k]A from signed digit bytes and valid tables, including both final T modes. |
| [decompress_r/](decompress_r/README.md) | Deferred ZIP-215 decoding of eight or sixteen encodings, including noncanonical y, both signs of zero, and rejection of nonsquares. |
| [torsion/](torsion/README.md) | The returned lane mask equals the full ZIP-215 cofactor check, including the all-lanes early return. |

## What to audit

Use the [shared audit surface](../README.md#shared-audit-surface) for the
machine, memory, and mathematical assumptions. For each release, follow the
routine’s inputs from its caller to the public theorem and its outputs back
to the caller. For production batch verification, start with the
SIMD-0376 admission loop called by Rust. Check its descriptor handoff to the
cofactored kernel, the initial fetch, read and store permissions for the complete run, the return
registers, and the correspondence between original inputs and output bytes.
[Batch contracts and audit guide](verify_batch/README.md) ·
[Rust driver](../../src/verifier/driver.rs) · [Descriptor layout](../../src/batch.rs) ·
[Batch assembly](../../src/wide/avx512ifma/verify_batch.S)

1. **Identify the code.** Use the exact release ELF. Independently compare its
   digest, symbol name, address, size, and bytes with the audit manifest and
   retained symbol file. The extractor cross-checks the file offset from
   `.text` against the executable load segment. For the ladder, check the
   wrapper and both callees in the same ELF and the relative call targets.
   For radix16, check the wrapper and its scalar reducer together. For deferred
   decoding, use an ELF retaining the decoder, the torsion product helper and pow2.
   [ELF extraction](../elf.py) · [Manifest contents](../evidence.py)
2. **Read the public statement.** The Rust entry’s contract is in `verify_batch/coq/EntryContract.v`. Each component guide links to its own statement. For a
   standalone pow2, double4, cached-add or scalar reduction call, follow
   `core_return` to the ABI premises and the arithmetic result on the returned
   core state. Each statement also binds the decoded program to the ELF bytes.
   The internal `Native.region_result` theorem supplies the region interpreter’s
   write coverage and initialization guarantees to callers that use its trace.
   The ELF test constructs physical entries satisfying all four public ABIs,
   including every pair of cached-add flags. For the ladder step, read `ladder_contract`, its read and write regions, and
   the `group_result` on the final core memory. For torsion, read
   `core_return` and `lane_result` for the mask, point premises and group
   equation. The mask contract bounds every read and write on the returning core execution.
   For staging, check the signed entry index, source extents and every output row in `stage_contract`.
   [Physical entry witnesses](verify_batch/tests/LeafEntries.v) · [Common call result](../machine/core/theory/SysV.v) · [Ladder contract](ladder_step/coq/Audit.v)
3. **Match the caller.** Compare register arguments, Rust layout, buffer
   lengths, aliasing, stack space, and numeric or point-representation premises
   with the actual call site. Read the entry witnesses to see concrete states
   admitted by the contract. Check that each property Rust consumes holds
   under the premises it supplies. For example, `MaybeUninit::assume_init`
   requires every output byte to be written even when the arithmetic result
   is conditional on input bounds. Each routine guide links its caller and
   the relevant predicates.
4. **Recheck the certificate.** Run the routine’s linked audit, or rebuild
   its retained sources for replay. Inspect the generated `Checked.v` for the
   fully qualified theorem and expected type, including the extracted byte
   constant for a standalone symbol. Require `Closed under the global context`
   from `Print Assumptions checked` and a successful `coqchk` on the
   `Checked` module. This checks the proof and its dependencies. A human
   can rely on that replay for the intermediate proofs and check whether the
   public type and its definitions express the desired claim. [Theorem selection and checks](../proof_build.py)

### Shared crate definitions

| Module | What to check |
| --- | --- |
| [Wide51.v](Wide51.v) | `cell` selects qword `8*i + lane`. Trace `field_at`, `point_values`, and `cache_values` to the Rust field order. Check which coordinates each bound covers. |
| [Radix16Output.v](Radix16Output.v) | Both scalar entry points expand four biased qwords into 64 signed digit bytes. The routing proof relates each output byte to its source lane and nibble. |
| [PointFrame.v](PointFrame.v) | For double4 and cached addition, check the 1,280-byte scratch area, alignment padding, saved RBP, caller and nested return slots, and the writable byte interval. An overly broad interval weakens caller-memory preservation. |
| [FieldSymbolic.v](FieldSymbolic.v), [FieldKernel.v](FieldKernel.v) | The shared checker for double4 and cached addition takes the decoded instructions, input intervals, output bounds, and target field expressions. Its soundness theorem requires the mask register, loads, initial values, and refinement hints to satisfy their specifications. Coq checks those obligations at each use. |
| [routes/](routes) | Instruction sequences particular to this crate's assembly, proved against the byte-level interpreter: the six-register frame prologue and epilogue, aligned row loads and stores, RIP-relative broadcast runs, qword permutations, vector outputs and spills, and the wrapped-call rule for vector procedures. |
| [post_hash/](post_hash/README.md) | Check the scalar-to-ladder handoff, and output lane mapping used by the ZIP-215 scorer. |
| [field51/](field51/README.md) | The shared radix-51 circuit checker proves field congruence, limb bounds and positive representatives at the supplied cuts. Both mask routines use its [zero and mask lemmas](field51/RootMasks.v). |

## Build and audit

Supported builds always use assembly. The `asm` feature is retained for
compatibility. Each
`verify-asm-*` feature also checks the named standalone routine during the
build and embeds the bytes that passed. Staging, radix16, ladder, torsion,
decoding and post-hash audits check the linked
symbols in the release ELF.

Run the build commands from the repository root.

```sh
export RUSTFLAGS="-C target-feature=+avx512f,+avx512bw,+avx512dq,+avx512ifma"
cargo build --release
cargo build --release --features verify-asm-pow2,verify-asm-double4,verify-asm-cached-add,verify-asm-scalar
```

The proof and audit tools require Python 3.8 or later, LLVM MC (`llvm-mc`
or `LLVM_MC`), GNU binutils (`nm`, `objcopy`, `objdump`), and Coq with its
standard library (`coqdep`, `coqc`, `coqchk`). The ladder and torsion group proofs and
the full shared-library build additionally require Coqprime
(`libcoq-coqprime` on Ubuntu).

Each audit checks the public theorem against its expected contract in
`Checked.v`, checks that its assumptions are closed, and runs `coqchk`.
The retained audit includes the sources and `_CoqProject` for replay. Its
manifest records the checked declaration and each linked symbol’s address,
size, and digest.

### Edit the component proofs

For a Coq editor or an incremental build, create one project for the ZIP-215
entry and its component proofs. Use the same unstripped executable and
component audit directory as the batch audit.

```sh
python3 -B verification/crate/verify_batch/audit.py "$ELF" \
  --dependencies "$AUDITS" --output "$PROJECT" --project-only
make -C "$PROJECT" -j4 VerifyBatch/Object.vo
```

Open `$PROJECT/_CoqProject`. Handwritten modules link to the checkout, so
edits affect the source files. Generated modules contain the bytes, addresses
and tables for that ELF. The normal audit produces the kernel-checked release
certificate. [Project builder](verify_batch/audit.py)

## Reuse a shared Coq build

CI builds the shared libraries once per job with `coq_makefile` and GNU Make.
To reuse them locally across build-time proofs, audits, mutation tests, and
machine conformance runs, choose a fresh output directory.

```sh
python3 -B verification/proof_build.py "$PWD/target/shared-coq" --jobs 4
export ED25519_SIMD_COQ_LIBRARIES="$PWD/target/shared-coq"
```

Each consumer checks the Coq version and the digests of project files, sources,
and compiled objects. With the variable unset, it builds its shared dependencies
from source.

Run `python3 -B verification/test_evidence.py` to check report replay, seed
provenance, and audit manifest integrity. With Coq on PATH, it also checks
that a weakened public theorem fails the expected-type check.
