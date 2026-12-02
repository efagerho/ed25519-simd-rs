# Symbolic proofs for the x86 core

The production entry theorem states a run of the physical machine. These optional modules construct witnesses for that run. `assembly/` translates listings into core instructions. `regions/` tracks positioned vector buffers and stack slots. `packing/` names the instructions of indexed loads and packed rows, and `masks/` handles opmask operations. Every evaluator a component proof relies on is linked to `Access.run` on the core state itself: the proof states one permission-checked core run, and the evaluator only computes what that run reaches. [Core semantics](../core/README.md) · [Production theorem](../../crate/verify_batch/coq/Production.v)

The region traversal takes each branch once and can annotate its effects with instruction addresses. [Block traversal](regions/Blocks.v)

## What is proved

| Evaluator | Theorem | File |
| --- | --- | --- |
| Complete `Blocks` routine with a recorded byte execution. `byte_run_with_access` also proves the opmask registers unchanged; `call` states the SysV return and the final bytes on the returned core state | `byte_run_with_access`, `call` | [RegionRun.v](regions/RegionRun.v) · [RegionCore.v](regions/RegionCore.v) |
| `Instructions.run`, a straight-line vector kernel evaluated per lane | `execute_kernel` | [Kernel.v](assembly/Kernel.v) |
| A register kernel split into procedures by direct calls; the lanes are those of `Instructions.run` over the instructions the route passes | `traced_run` | [KernelCalls.v](assembly/KernelCalls.v) |
| Mask branches and stack spills decoded from the linked bytes | `trace_sound`, and `placed_return` for a caller that states the entry conditions | [WalkSound.v](WalkSound.v) |
| A decoded block stepped on a symbolic core state by the tactic `symbolic` | `walk_run`, `run_call`, `run_outside` | [Symbolic.v](../core/theory/Symbolic.v) |
| Qword permutations and vector stores on symbolic qwords | `interpret_run`, `interpret_aligned_walk` | [SymbolicPacking.v](../core/theory/SymbolicPacking.v) · [SymbolicBlocks.v](../core/theory/SymbolicBlocks.v) |
| Qword and byte operations on a row buffer addressed through RDI | `execute` | [SymbolicRows.v](../core/theory/SymbolicRows.v) |
| Register-only qword comparisons into opmasks, masked additions and blends, one lane at a time | `execute` | [SymbolicMasks.v](../core/theory/SymbolicMasks.v) |

The four region routines use `byte_run_with_access`. Its only alignment
premise is `aligned_path`: the region RSP names must have a 64-byte aligned
origin at each `and rsp,-64` the walk executes. It proves a checked run with the same step count, returned registers and output bytes as the arithmetic proof. Coq checks each full memory-source IFMA operand against the placed buffer. For a POP or RET, the byte trace identifies the source slot as an incoming word or a previous push. This matters for a dynamically aligned frame whose last vector-sized cell also contains bytes above the caller’s return address. [Read permissions](regions/RegionAccess.v) · [Path proof](regions/RegionRun.v)

`RegionCore.call` states a region routine's result as its caller sees it: one
checked core run from the entry state to the caller's return address, with the
stack pointer and callee-saved registers restored (`SysV.returns_to`) and the
final bytes those of the recorded execution. The component contracts built on
it are composed at a CALL with `Symbolic.run_call`.

Every theorem is closed under the global context.

Qword addition, subtraction, multiplication and the 52-bit multiply-add are
single definitions in [core/Bits.v](../core/Bits.v): `Step.exec` computes with
them and so does every evaluator here. The masked-word comparison is
`Step.cmp_holds` at the predicate number the instruction encodes. Lane
selection under an opmask is `Step.selected`, and the source lane of an
unpack or a 128-bit shuffle is `Bits.unpack_source` or `Bits.shuffle_source`,
in the core and in the evaluators alike. Every evaluator reads `Instr.instr`,
the core's one instruction type: the names programs are written with (`AddRow`,
`LoadZmm`, `Invoke`, ...) are definitions that build core instructions, and
each evaluator has a `shape` predicate with an inversion lemma in place of case
analysis on a type of its own.

## How the link is made

A component proof states its block on the core: `forall s, pre s -> exists t,
Access.run perm pol n s = Some t /\ post t`, with values read from `t` through
`reg`, `lane`, `kbit`, `load` and `byte`. The same run checks every fetch
against the execute permission, every operand against the read permission and
every store against the store policy, so the values, the reads and the
confinement of the stores come from one execution.

For control code, the tactic `symbolic` builds that run instruction by
instruction from the decoded bytes. For long vector kernels it is cheaper to
evaluate the kernel once per lane: `Kernel.execute_kernel` relates the core
execution of a straight-line fragment to `Instructions.run`, and
`KernelCalls.traced_run` does the same across direct calls and returns. The
packed, row and mask interpreters in `core/theory` evaluate their blocks by
computation and prove the checked run they describe. A callee enters its
caller's run through its own `core_return` contract and `Symbolic.run_call`.
[Tactic](../core/theory/Symbolic.v) · [Kernel link](assembly/Kernel.v) · [Calls](assembly/KernelCalls.v)

The evaluators in `packing/` and `masks/` name the instructions of their
blocks as core instructions. `PackedOps` and `IndexedOps` evaluate packed-row
and indexed-load blocks to delayed expressions; `MaskedWordOps` evaluates one
lane of a masked qword block, and the `masked_words` probe compares it with
the core and with hardware. `MaskTrace` and `MaskPrograms` write mask
routines as core instructions and lay them out for the walker, and
`LowerVector` proves that each circuit gate computes the lane evaluator's value.
[Packed rows](packing/PackedOps.v) · [Indexed loads](packing/IndexedOps.v) · [Masked words](masks/MaskedWordOps.v) · [Mask listings](masks/MaskTrace.v) · [Gate lowering](masks/LowerVector.v)

The row and mask interpreters assemble their blocks with `Encode.encode` and
compare the result with the loaded bytes, after which `RoundTrip.decode_encode`
gives the core's decode of every instruction they execute.

## Region-based routines

The public theorems for pow2, double4, cached addition and scalar reduction
each expose `core_return`. They give a finite `Access.run` from the loaded entry
to the caller's return and state the arithmetic result on the same returned
byte memory. The batch decoder uses the pow2 read permissions at its nested call, and the key-table builder composes the cached-add `core_return` for each digit. Both resume on the physical return state under the parent store policy. [Decoder handoff](../../crate/verify_batch/coq/PowerReturn.v) · [Key-table call](../../crate/key_table/coq/AddCall.v)

`RegionRun.byte_run_with_access` uses the recorded path as a witness. Coq checks the
decoder against every body instruction, fragment and terminator at its linked offset.
`Operations.operation` relates a decoded instruction or fragment to the previous lane and
buffer proofs. `Transfers.transfer_sound` checks the live condition flag,
the physical stack address, permissions for a push, and the word loaded by
a pop. The byte-execution theorem supplies these memory facts for every
trace prefix. The simulation composes the runs under one store policy.
[Operations](regions/Operations.v) · [Transfers](regions/Transfers.v) · [Path composition](regions/RegionRun.v)

## Composition at the batch entry

The SHA-512 contract relates the digest calculation to the eight digests
stored on the core. The batch entry passes the physical SHA return state
to the scorer. [Core return](../../crate/sha512_challenge/coq/Full.v) · [Batch handoff](../../crate/verify_batch/coq/HashNative.v)

The ladder-step wrapper runs its encoded caller instructions between the physical
returns of double4 and cached addition. The full ladder composes that wrapper
with the staging returns and the actual loop counter and branch. The arithmetic
proof for each return applies to the memory on that same execution.
[Wrapper run](../../crate/ladder_step/coq/Wrapper.v) · [Ladder loop](../../crate/full_ladder/coq/LoopNative.v)

The batch contract starts in the core state supplied by the caller and ends
at its saved return address. One induction composes the preparation, hash,
policy scorer and scatter for each eight-row window. A rejected window and a
partially filled final window satisfy the same invariant. At each back edge
the proof keeps the verdicts already written at their original output indices.
The final state specifies every signature verdict, the restored stack and
callee-saved registers, and the bytes outside the permitted write regions.
[Public contract](../../crate/verify_batch/coq/EntryContract.v) · [Window induction](../../crate/verify_batch/coq/BatchRun.v) · [Scatter and return](../../crate/verify_batch/coq/ScorePublishCore.v)

## An independent ISA specification

Both the core and the symbolic evaluators are handwritten from the Intel SDM,
so the theorems above relate two views of this repository's semantics.
The open obligation is a theorem against an independent ISA specification:
for every valid instruction `i` and every state meeting its preconditions,
decoding `encode i` there consumes the whole encoding, and one step there
agrees with `Step.exec` on registers, flags and memory. That includes the
fallthrough address, both branch targets, and the return address a call pushes
and a return pops. Until then, the conformance suite compares the core with
Intel XED and with hardware on concrete cases.
[Conformance](../README.md#how-the-model-is-checked)

## Coverage of the audited symbols

The core decoder covers the instruction forms used by the audited symbols.
For the SHA-512 challenge and
ZIP-215 flush, Coq checks that decoding and re-encoding accounts for the
entire linked symbol. Other symbols can include alignment padding or inline
literal data. Coverage of the instruction encoding and coverage of the
execution from a routine’s entry to its return are separate checks.
[Linked decoding certificate](../../crate/verify_batch/coq/CoreMachine.v) ·
[Decoder soundness and completeness](../core/theory/RoundTrip.v)
