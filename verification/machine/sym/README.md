# Symbolic proofs for the x86 core

The production entry theorem states a run of the physical machine. These optional modules construct witnesses for that run. `assembly/` translates listings into core instructions. `regions/` tracks positioned vector buffers and stack slots. `cursors/` follows linked scalar callers. `packing/` handles indexed loads and packed vectors, and `masks/` handles opmask operations. Each family includes the proofs that transfer its results to the core. [Core semantics](../core/README.md) · [Production theorem](../../crate/verify_batch/coq/Production.v)

A deterministic symbolic transition can report zero or more events. The same finite-trace relation handles fetch from a linked list of bytes and fetch from updated memory. The region traversal takes each branch once and can annotate its effects with instruction addresses. The exact write history of a physical run can also be recovered directly from the core store-policy theorem. [Finite traces](Trace.v) · [Block traversal](regions/Blocks.v) · [Physical stores](../core/theory/StoreEvents.v)

## What is proved

| Interpreter | Theorem | File |
| --- | --- | --- |
| Complete `Blocks` routine with a recorded byte execution. `byte_run_with_access` also proves the opmask registers unchanged; `call` states the SysV return and the final bytes; `exported` converts the returned state for a cursor caller | `byte_run_with_access`, `call`, `exported` | [RegionRun.v](regions/RegionRun.v) · [RegionABI.v](regions/RegionABI.v) |
| `ScalarBytes.step`, on each valid core instruction it has a step for | `step_sim` | [StepSim.v](cursors/StepSim.v) |
| `ScalarBytes.fetch`, one fetch from a symbol's bytes | `fetch_sim` | [FetchSim.v](cursors/FetchSim.v) |
| `MappedFetch.run`, n fetches from live memory with each intermediate RIP in the symbol | `run_sim_in_image`, `run_sim` | [FetchSim.v](cursors/FetchSim.v) |
| A scalar fragment starting at the physical state returned by a callee | `from_state` | [ScalarRun.v](cursors/ScalarRun.v) |
| `LinkedRun.segment` and `LinkedRun.returning` on cursors | `segment_sim`, `returning_sim` | [FetchSim.v](cursors/FetchSim.v) |
| `MaskTransfer.tick` (VPMOVQ2M, KMOVW) | `tick_sim` | [MaskSim.v](masks/MaskSim.v) |
| `PredicateFlags.test` (KORTESTW) | `test_sim` | [MaskSim.v](masks/MaskSim.v) |
| `MaskedResult.execute`, a block of masked vector and opmask operations | `masked_block_sim` | [BlockSim.v](masks/BlockSim.v) |
| `PredicateBlock.execute`, a block of comparisons into opmasks | `predicate_sim` | [BlockSim.v](masks/BlockSim.v) |
| Mask branches and stack spills decoded from the linked bytes | `trace_sound`, and `placed_return` for a caller that states the entry conditions | [WalkSound.v](WalkSound.v) |
| Indexed loads, including addresses obtained from earlier loads | `execute_sim`; `execute_checked` gives the permission-checked run in one statement | [IndexedSim.v](packing/IndexedSim.v) · [IndexedAccess.v](packing/IndexedAccess.v) |
| Packed vectors with interleaved row loads and stores | `execute_checked` | [PackedSim.v](packing/PackedSim.v) |
| Masked word arithmetic and comparisons with memory operands | `execute_sim`; `execute_checked` gives the permission-checked run in one statement | [MaskedWordsSim.v](masks/MaskedWordsSim.v) · [MaskedWordsAccess.v](masks/MaskedWordsAccess.v) |

The four region routines use `byte_run_with_access`. Its only alignment
premise is `aligned_path`: the region RSP names must have a 64-byte aligned
origin at each `and rsp,-64` the walk executes. It proves a checked run with the same step count, returned registers and output bytes as the arithmetic proof. Coq checks each full memory-source IFMA operand against the placed buffer. For a POP or RET, the byte trace identifies the source slot as an incoming word or a previous push. This matters for a dynamically aligned frame whose last vector-sized cell also contains bytes above the caller’s return address. [Read permissions](regions/RegionAccess.v) · [Path proof](regions/RegionRun.v)

[RegionABI](regions/RegionABI.v) imports a caller cursor into a region routine and relates its return to the same caller, including all mask registers. Both pow2 and cached addition use this rule at nested calls.

[CursorProgram](cursors/CursorProgram.v) composes scalar calls, predicate blocks, masked vector operations and mask transfers. Its composition theorem uses the confinement of the final cursor to discharge the policy for each nested instruction.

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
analysis on a type of its own. Most evaluators still run on their own state
record; the simulation theorems above tie it to the core state.

## How the link is made

[Related.v](cursors/Related.v) defines `related s carry ks c`: the core state `c`
reads the same registers, lanes, flags, memory bytes and opmask bits as the
cursor CPU record `s`, its carry flag `carry` and its opmask bank `ks`. A flag the
cursor state does not know may have any value on the core. Its values are
unbounded integers and rely on `well_formed`; the core reduces on every read.
Writes therefore preserve the relation with no range condition, and
`well_formed` is needed only to read.

A proof that starts from a core state does not have to supply a record.
`StateView.cpu c` is the record whose fields are the canonical reads of `c`;
`StateView.words` and `StateView.represents` prove it well formed and related
to `c`, and `reg_view` and `word_view` read a register or a stored qword back
without either argument. `BlockPipeline.execute_view` is the block theorem in
that form. The cursor proofs of the components remain stated on an arbitrary
related record. [State view](cursors/StateView.v)

The byte-level interpreter has no decoder and no instruction type of its
own. It decodes with `Decode.decode` and steps on the core instruction;
an instruction outside `ScalarBytes.supported` has no step. `step_sim` in
[StepSim.v](cursors/StepSim.v) proves, once and for every valid instruction,
that the cursor step and `Step.exec` take related states to related states. `fetch_sim` combines it with
`Basics.decode_app`: the fifteen bytes the core fetches begin with the
symbol's bytes, so both machines execute the same instruction. The run
theorems require what the cursor proofs already establish: the code stays
mapped because every store is confined to a region disjoint from it. The same confinement evidence discharges the core store policy at each instruction, including writes that leave the old byte value intact.

A scalar routine with branches or a loop can use an invariant to identify the fetched instruction and its readable operands. `FetchAccess.returning` carries that invariant through the byte trace and yields a permission-checked core run to the physical return. Scatter uses the unsigned loop test to bound reads from its metadata. [Return rule](cursors/FetchAccess.v) · [Scatter invariant](../../crate/verify_batch/coq/ScatterAccess.v)

The opmask evaluators compare memory at the instruction pointer with
`Encode.encode` of the instruction they execute, after which
`RoundTrip.decode_encode` gives the core's decode.

Both block interpreters compare live memory with their assembled bytes and
check that the entire image fits in the 64-bit address space.
`MaskedResult` evaluates a list of core instructions placed at an offset in
the image, and `masked_block_sim` proves the core run of that list.
For a predicate block, `PredicateBlock.lanes` proves that its compares and
unions return the same mask bits as the full masked-word evaluator.
`predicate_sim` then applies the existing `MaskedWordsSim.execute_sim` to
those bytes. Its result covers all eight vector lanes, all 64 bits of each
opmask, the general registers, flags and memory. KORW writes the low
sixteen bits and clears bits 16–63. The signature-scalar comparison instantiates
it under a policy that rejects every store.
[Block proof](masks/MaskedWordsSim.v) · [Linked comparison](../../crate/signature_scalar/coq/Comparison.v)

`IndexedSim.execute_sim` covers the indexed-load evaluator, including pointers
loaded by earlier instructions. It relates the GPRs, vector lanes, defined
zero flag, predicate registers and byte memory after the entire block. It preserves the incoming carry flag when all decoded operations preserve CF.
Signature-scalar preparation composes this run directly with the masked
comparison from the linked symbol entry. The theorem uses total byte memory.
[Indexed block](packing/IndexedSim.v) · [Linked prefix](../../crate/signature_scalar/coq/Comparison.v)

`PackedSim.execute_checked` covers every packed operation. It checks the
aligned-store precondition, executes reads against earlier row stores, and
proves that the remaining linked bytes survive each instruction. The
signature-scalar public theorem uses it to follow digit stores through the
return to the caller and states the acceptance criterion on the final core state.
[Packed block](packing/PackedSim.v) · [Byte and qword views](packing/PackedView.v) · [Linked return](../../crate/signature_scalar/coq/CoreReturn.v)

Indexed blocks can certify data reads using the effective-address expressions
collected while following input pointers. Masked comparison blocks check each
RIP-relative literal, and the packed-block theorem permits reads only from
rows named by a load. The signature-scalar entry composes these checks with
its return-slot read into a single permission-checked run.
[Indexed reads](packing/IndexedAccess.v) · [Literal reads](masks/MaskedWordsAccess.v) · [Packed rows](packing/PackedSim.v) · [Signature-scalar contract](../../crate/signature_scalar/coq/Audit.v)

A caller can compose indexed loads and packed blocks with `BlockPipeline.sequence`. It checks each block against the remaining bytes, carries the live registers and memory into the next block, and protects the code under one output policy. The same composition rule checks fetches in the block sequence and checks operand reads against a caller-supplied permission on each intermediate state. Table staging uses it for all three operands, followed by a checked return-slot read. The digest wrapper uses the packed-block rule after the real scalar reducer returns. Its native theorem follows the original saved destination pointer through POP, packs the reduced words and checks the returned digits against the initial 512-bit values. The canonical CPU view reads its arguments directly from the core state. [Composition rule](packing/BlockPipeline.v) · [Core-state view](cursors/StateView.v) · [Staging return](../../crate/stage_round/coq/CoreRun.v) · [Digest return](../../crate/radix16/coq/CoreRun.v)

A successful core run can hand its final state to a cursor-based caller.
For each instruction the trace records its RIP and enough store events to
replay the resulting bytes. For any replacement store policy, the same run
succeeds exactly when every recorded byte is writable. This detects writes
that leave memory unchanged. [Core-to-cursor handoff](cursors/CoreWrites.v) ·
[Same-value store test](../tests/WriteFootprints.v)

For a mask-returning callee, the handoff preserves the checked run and reads RAX, the return address and the restored registers from its final CPU. The ZIP-215 caller applies the torsion theorem directly. [Mask return](masks/MaskCall.v) · [ZIP-215 call](../../crate/verify_batch/coq/ZipTorsion.v)

## Region-based routines

The public theorems for pow2, double4, cached addition and scalar reduction
each expose `core_return`. They give a finite `Access.run` from the loaded entry
to the caller's return and state the arithmetic result on the same returned
byte memory. The batch decoder uses the pow2 read permissions at its nested call, and the key-table builder uses the cached-add read permissions for each digit. Both resume on the physical return state under the parent store policy. [Decoder handoff](../../crate/verify_batch/coq/PowerReturn.v) · [Key-table handoff](../../crate/key_table/coq/CoreAdd.v)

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
to the scorer. [Core return](../../crate/sha512_challenge/coq/Full.v) · [Batch handoff](../../crate/verify_batch/coq/HashCallCore.v)

The ladder-step wrapper runs its encoded caller instructions between the physical
returns of double4 and cached addition. The full ladder composes that wrapper
with the staging returns and the actual loop counter and branch. The arithmetic
proof for each return applies to the memory on that same execution.
[Linked callers](cursors/CallerRun.v) · [Cursor composition](cursors/CursorRun.v)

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
so the simulations above relate two views of this repository's semantics.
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

[CursorPath.sound](cursors/CursorPath.v) composes fetched segments and bounded returns across linked symbols. The last cursor’s confined log covers every intermediate store. The conclusion is one core run with the same final registers, flags, memory and instruction pointer.
