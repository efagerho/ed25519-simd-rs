# Formal verification

This directory contains the Coq proofs for the crate’s x86-64 assembly routines.

| Folder | Contents |
| --- | --- |
| [machine/](machine/README.md) | The x86-64 instruction model, memory and calling conventions, and tests against native hardware and Intel XED. [machine/core/](machine/core/README.md) is the single-semantics machine intended for reuse. |
| [arithmetic/](arithmetic/README.md) | General proofs about integer expressions, polynomial identities, bounds, and radix representations. |
| [sha512/](sha512/README.md) | The byte-oriented FIPS 180-4 definition of SHA-512, padding and block-size proofs, and known-answer checks. |
| [curve25519/](curve25519/README.md) | Field and scalar arithmetic, Edwards point formulas, and their relationship to the group law. |
| [ed25519/](ed25519/README.md) | The SIMD-0376 signature criterion and its equivalence to point screening followed by the cofactored equation. |
| [crate/](crate/README.md) | Shared SIMD representations, the public theorem for each assembly routine, and instructions for auditing a linked executable. |

## Shared audit surface

Coq checks a statement about a program in this repository’s machine model.
For a native release, the auditor checks that the CPU executes the certified
bytes, that the model describes their effects, and that the theorem supplies
the guarantees the Rust caller needs.

The public batch theorem starts at the symbol Rust calls. For any batch size it exhibits one finite `Access.run` through RET. It checks the result against the SIMD-0376 equation on each original descriptor’s key, R, S and message bytes. The read, execute and store permissions are determined by the initial physical state and linked image. The same permissions apply inside every call. [Production contract](crate/verify_batch/coq/EntryContract.v) · [Caller audit](crate/verify_batch/README.md)

**Instructions.** The core fetches bytes at RIP, decodes them, then updates the architectural registers, flags, vector lanes, opmasks and memory. An auditor checks that the modeled instructions match the CPU, including operand widths, effective addresses, IFMA halves, masked lanes, branch conditions and the return address pushed by CALL. The decoder round-trip theorem checks consistency with the encoder. Intel XED and hardware provide independent comparisons on concrete inputs. A general proof of agreement with an external x86 specification remains open. [Core semantics](machine/core/README.md) · [Conformance coverage](machine/README.md#how-the-model-is-checked)

**Memory and the ABI.** Memory is a total function from addresses to bytes. In a successful `Access.run`, every fetched byte must be executable, each active data operand including implicit stack reads must be readable, and every byte written must be writable. These checks include stores that write back the old value. Audit the footprint calculation and the caller’s mapping, alignment, non-aliasing conditions, stack space and SysV register convention. The caller also supplies a CPU and OS with the required instructions enabled. The model covers sequential execution. Timing, concurrency, asynchronous faults and side channels are outside its scope. [Access checks](machine/core/Access.v) · [Bytes and registers](machine/core/State.v) · [Calling convention](machine/core/theory/SysV.v) · [Read dependence](machine/core/theory/ReadDependence.v)

**Symbolic proofs.** Region-tagged pointers, scalar cursors, packed rows and mask circuits help Coq compute proof witnesses. Their soundness lemmas relate them to the decoded instructions and the same physical registers and memory used by the production theorem. The core builds independently of these evaluators. Some standalone component theorems also expose grouped formulas or write traces. Their component guides identify the guarantees for each entry and calling mode. [Symbolic proof guide](machine/sym/README.md) · [Component contracts](crate/README.md)

**Mathematical meaning.** Check the field prime, scalar order, radix and limb
weights, Edwards curve and group law, and the predicates saying which point
an XYZ, extended, or cached representation denotes. An incorrect modulus or
coordinate convention changes the meaning of every theorem that uses it.
The soundness of the polynomial and interval checkers, the primality proof,
and the connection from coordinate formulas to the group law are themselves
kernel-checked results. [Arithmetic library](arithmetic/README.md) · [Curve definitions and representation theorems](curve25519/README.md)

For SIMD-0376, check the bound on S, the canonical encodings of A and R, the
small-order exclusions and the cofactored signature equation. The challenge
hashes the original R, public key and message bytes. [Ed25519 audit surface](ed25519/README.md)

For SHA-512, the reference is a Coq function from message bytes to digest
bytes. An auditor checks that it transcribes FIPS 180-4, including the constants,
word and byte order, and padding. [SHA-512 audit surface](sha512/README.md)

**Proof and release evidence.** Trust rests on Coq’s kernel and a working proof
checking toolchain. A closed theorem establishes its stated contract in the
model. The listing generator must produce a program whose encoding equals the
supplied bytes. Identifying those bytes in the intended executable is an
external check. Intel XED checks decoding
and native comparisons check execution on concrete cases. Refinement to an independent x86 ISA
specification remains open. [Hardware conformance](machine/README.md#how-the-model-is-checked) · [ISA refinement obligation](machine/sym/README.md#an-independent-isa-specification) · [Release audit procedure](crate/README.md#what-to-audit)
