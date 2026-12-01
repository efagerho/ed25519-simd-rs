# x86-64 instruction model

The reusable x86-64 model fetches an instruction at RIP, decodes its bytes and
updates one state containing registers, flags, opmasks and byte memory.
Every successful `Step.run` obeys its store policy. Memory is a total byte
function. A successful `Access.run` additionally checks each instruction’s
encoded bytes against an execute permission and each active data operand
against a read permission. Auditors should check that the caller provides
those regions. `State.bytes_at` states which concrete bytes an image contains.
[Core semantics](core/README.md) · [Refinement coverage](sym/README.md) · [File guide](CODE_LAYOUT.md)

## Core and symbolic proofs

The architectural state, instruction set, encoder, decoder and step function live in `core/`. Its theory proves the effects of calls, returns, memory accesses and SysV stack frames. It builds and kernel-checks independently. [Core](core/README.md) · [SysV](core/theory/SysV.v) · [Store footprints](core/theory/StoreEvents.v)

The optional symbolic library contains the assembly frontend, a walker for mask branches, and certificates for region-tagged arithmetic, scalar cursors, opmasks and packed rows. Each family keeps its evaluator beside the theorem connecting it to physical execution. The crate owns routes specific to its linked programs. [Symbolic library](sym/README.md) · [Crate routes](../crate/routes)

## How the model is checked

The [release exporter](tests/ExportCases.v) walks every operation of each block.
Its two coverage theorems preserve instruction order and multiplicity and locate
each vector fragment instruction at the byte offset of its encoded prefix.

The vector corpus combines fixed cases for each vector instruction family with a
deterministic boundary sweep. Each backend uses the same inputs. [Fixed cases](tests/cases) · [Boundary sweep](tests/overflow.py)

| Backend | What it checks |
| --- | --- |
| `model` | Coq places the encoded instruction in the core machine's memory and takes one `Step.step`, which fetches, decodes and executes it. The row is rejected unless the lane evaluator accepts the instruction (`encodable`) and `run` gives the same lanes. The runner checks all eight destination lanes against any supplied `expected` vector and the encoding against any supplied `bytes`. The boundary sweep computes its expected vectors independently with Python integers. [Coq oracle](tests/model/Oracle.v) |
| `xed` | Adds an independent decode of Coq's bytes with Intel XED in 64-bit mode. Checks include instruction length, mnemonic, operand order and access, registers, immediate, vector width, EVEX modifiers and load addressing. [XED decoder](tests/xed/decode.c) |
| `native` | Adds execution on x86-64 Linux with AVX-512F, DQ and IFMA; the differential comparison and three block probes also need BW. The runner verifies that the assembled instruction matches Coq's bytes, executes it in a child pinned to the reported CPU, and compares all 32 ZMM registers. [Native runner](tests/native/backend.py) |
| `all` | Runs all three checks. |

- **Arithmetic.** Addition, subtraction and multiplication cover operands around powers
  2²⁶, 2³², 2⁵¹, 2⁵² and 2⁶³, and the largest qwords. Exact results of
  2⁶⁴−1, 2⁶⁴ and 2⁶⁴+1 must produce 2⁶⁴−1, 0 and 1. [Multiplication boundary vector](tests/cases/arithmetic.jsonl)
- **IFMA.** Both forms ignore operand bits above bit 51 and select the low or
  high 52 bits of the product. Tests choose the accumulator so the sum lands
  just below, at or just above 2⁵² and 2⁶⁴. A sum of 2⁵² survives and a sum
  of 2⁶⁴ wraps to zero. Register and full-vector memory sources share the
  same arithmetic. Memory cases cover unaligned data, aliased accumulator/LHS,
  high registers, SIB bases, and zero, compressed and full displacements.
  [Register vectors](tests/cases/ifma.jsonl) · [Memory vectors](tests/cases/ifma-memory.jsonl)
- **Shifts.** Left and logical right shifts cover all 256 immediate counts,
  including inputs with bit 63 set. Counts from 64 through 255 produce zero
  in every lane.
- **Registers and loads.** Cases cover aliased source and destination registers,
  loads from unaligned private storage, compressed 8-bit displacement limits
  and both signed 32-bit displacement extremes. [Move and load vectors](tests/cases/move.jsonl)

For each release audit, Intel XED starts at `ed25519_simd_verify_batch` and
follows both sides of every direct conditional branch, each call target and
each return site. The check also covers routines in the proof manifest
that the entry does not reach. Coq must agree on every visited instruction
boundary, transfer class, condition and signed displacement. The hardware
probes below check instruction effects on concrete inputs.
[Linked control-flow check](tests/xed/policy_flow.py) · [Core comparison](tests/ControlFlow.v)

The eleven native block probes execute linked bytes on the core and compare the
returned stack pointer and observations with hardware. Ten also compare with
the symbolic evaluators. The SHA tail probe places the first inaccessible byte
immediately after the last message byte and exercises every partial-row length.
Intel XED checks the vector corpus in full, including vector width and EVEX
modifiers. A second corpus of 36 scalar, control-flow, opmask and masked byte
encodings is compared on mnemonic, length, registers, immediate and memory
operand only.
[Core probe entry states and observations](tests/CoreProbes.v)

The differential comparison covers the instruction semantics the probes do not
reach. For each of the 77 instruction constructors that fall through, it draws
valid operands and a whole entry state, takes one `Step.step` on the bytes
`Encode.encode` returns, and executes the same bytes on the CPU from the same
sixteen general registers, thirty-two ZMM registers, eight opmasks, ZF, CF and
data bytes. Every one of those is compared afterwards, so the carry flag after
arithmetic, shifts, `BTS` and `KORTESTW` is checked against hardware here.
A flag the model reports as unknown is not compared. A case the model refuses,
such as a misaligned aligned move with an enabled lane, is counted and not
executed. Calls, returns and jumps are left to the block probes. A default
native run draws sixteen cases per constructor from `--seed`; `--differential N`
changes the count. The comparison does not cover faults or the permission
checks of `Access.step`.
[Entry state and report](tests/Differential.v) · [Generator and comparison](tests/differential.py) · [Runner](tests/native/differential.c)

| Probe | Observations |
| --- | --- |
| `control` | A callee decrements ECX and the caller branches on its ZF. Eight inputs exercise both branch outcomes and 32-bit wraparound. The harness checks RAX, RCX, ZF and stack restoration. [Coq](tests/Control.v) · [Assembly](tests/native/control.S) |
| `flags` | Checks `test`, signed immediate comparison and conditional branches. Compares the result and final ZF across eight inputs. [Coq](tests/Control.v) · [Assembly](tests/native/flags.S) |
| `tail` | For input lengths 0 through 63, a protected page checks byte and qword load masks. Misaligned aligned-opcode loads and stores with only mask bit 8 set must succeed and preserve the input. [Coq](tests/CoreProbes.v) · [Assembly](tests/native/tail.S) · [Page boundary](tests/native/tail.c) |
| `mixed` | Seven seeds drive one to three loop iterations across scalar and vector blocks. An unaligned load, wrapping addition, aliased IFMA and store feed the next iteration. A SIMD instruction separates `dec` from `jne`. The harness checks RCX, ZF, stack restoration, all 32 ZMM registers and the stored vector plus both adjacent cells. [Coq](tests/Mixed.v) · [Assembly](tests/native/mixed.S) |
| `prologue` | Checks 32- and 64-bit immediates, broadcasts from RAX, stack adjustment in both directions, both `lea r8` encodings, vector loads and stores, and `vzeroupper`. Seven seeds exercise a private stack and three distinct unaligned buffers. The comparison covers RAX, RCX, R8 relative to the frame, restored RSP, all 32 ZMM registers, both inputs, output, stack scratch and guard cells. [Coq](tests/Prologue.v) · [Assembly](tests/native/prologue.S) |
| `aligned` | Eight seeds cover all four SysV stack padding cases and saved RBP values through `2^64−1`. Checks `push`/`pop rbp`, register copies, `and rsp,-64`, scratch-relative `lea` with zero and nonzero displacements, copies from RDX to RCX and RSP to R9, two nested calls, all ZMM registers, saved stack qwords, vector memory and guards. [Coq](tests/Aligned.v) · [Assembly](tests/native/aligned.S) |
| `masked_words` | Tests unsigned and gated qword comparisons, merged addition, blend selection and the sixteen mask bits read by KMOVW. Seeds with high bits set check that KORW clears the upper 48 bits on hardware and in both interpreters. Compares mixed lanes around the unsigned sign-bit boundary with hardware. [Coq](tests/MaskedWordProbe.v) · [Assembly](tests/native/masked_words.S) |
| `mask` | Broadcasts a linked RIP-relative qword, adds and subtracts memory operands, compares high ZMM registers into opmasks, branches on EAX, and combines two masks. The harness checks the complete image and the returned RAX for both branch outcomes and mixed lanes. [Coq](tests/Mask.v) · [Assembly](tests/native/mask.S) |
| `filter` | Checks RIP-relative broadcast multiplication and unsigned comparison, unsigned minimum, mask self-test and the returned mask across the sign-bit boundary. Both branch outcomes execute, but a zero mask returns zero on either path, so this probe cannot detect a wrong ZF for a zero mask; the differential comparison checks that flag. [Coq](tests/Filter.v) · [Assembly](tests/native/filter.S) |
| `packed` | Compares byte broadcast, wrapping subtraction, unpack and 128-bit block selection against hardware across six unaligned rows. Also observes a load after a store and the low and high register effects of VZEROUPPER. [Coq](tests/PackedRows.v) · [Assembly](tests/native/packed.S) |
| `indexed` | Runs scalar index arithmetic and zero extension, of which one bit reaches a load address. Checks VEX upper-half clearing, both half-insertion selectors, low and high qword unpacks, and aligned stores. [Coq](tests/Indexed.v) · [Assembly](tests/native/indexed.S) |

The aligned probe also covers `MOV rax, imm32` (`48 c7 c0`) with zero,
one, the scalar reducer's constant, and `2^31-1`, observing each value through
a broadcast to a separate ZMM register. `MovRaxImm32` accepts only
`0 <= imm < 2^31`, where sign extension is the identity; Coq domain tests
reject negative immediates and `2^31`.

Consumers can check that the probes exercise every scalar and control-flow
form in their program by proving `uncovered_caller_forms program = []`.
Forms distinguish the operation, instruction length, scalar destination or
address base where applicable, and displacement direction. Coverage counts
instructions in blocks reached by the default probe inputs. [Coverage check](tests/CallerForms.v)

The comparisons cover observable effects of successful executions. A theorem
that an independent ISA model decodes every encodable instruction in full and
agrees with its effects for every valid input remains open. Faults and caller
behavior have separate proof obligations. [Proof status](sym/README.md#an-independent-isa-specification)

## Model files

The assembly frontend translates certificate listings into core instructions. For straight-line vector fragments, Coq proves that evaluating a lane in the listing agrees with executing the decoded instructions on the core. [Assembly frontend](sym/assembly/ProgramLayout.v) · [Lane refinement](sym/assembly/Kernel.v)

The scalar cursor and region certificates use the core’s branch conditions, byte operations and store footprints. Their symbolic return states carry the register and memory facts needed by the arithmetic proofs. [Cursor proof](sym/cursors/StepSim.v) · [Region proof](sym/regions/RegionRun.v) · [Symbolic qword arithmetic](../arithmetic/x86/WordExpressions.v)

Lane arithmetic uses the same word operations as the core step. Each
interpreter translates instructions to the core encoding. [Word operations](core/Bits.v) · [Instruction effects](core/Step.v) · [Encoding](core/Encode.v)

A vector-kernel instruction is a core instruction. `Machine.sym.assembly.Instructions`
exposes one constructor function per supported form (`Add dst a b`, `Load dst base disp`, ...)
and `encodable` to check the form and its operands; the core encoder gives its bytes. `run load code registers`
returns the final lane value of each register. The caller supplies unsigned
64-bit register values and a read-only memory view. For lane `j`,
`load base disp` supplies the unsigned little-endian qword at
`GPR[base] + disp + 8*j`. [Instruction interface](sym/assembly/Instructions.v)

`agreement_sound` proves when two executions of a vector instruction list
agree on selected output registers. It tracks which input registers and loads
agree, including the case where self-XOR clears an arbitrary old value.
[Register dependency lemmas](sym/regions/Dependencies.v)

For mask-dependent branches, `program_tree` decodes core instructions at
actual byte addresses and builds both successor paths. `result` evaluates each comparison and
chooses the branch using the eight lane bits tested in an opmask or copied to EAX.
The supported memory operands read immutable input vectors or symbol bytes and spill to
a private qword stack. Each stack store records the relocated return address,
incoming RBP, or vector lanes computed at that instruction. The selected
branch determines both EAX and the chronological byte log. At RET the core reads the return address from the live byte memory. The caller resumes with the returned registers, flags and opmasks. A fetch into padding, an invalid stack reload, and
an exhausted instruction budget all reject the path. The shared audit guide
describes how this execution relates to the native caller. `trace_sound`
proves every result sound for `Access.run`. Each fetch stays within the
linked images. Data reads lie in the images, input rows, private stack or
caller return slot. The run stores only into the private stack and returns
the mask in RAX. [Walker](sym/Walk.v) · [Soundness](sym/WalkSound.v) · [Circuits](sym/Circuit.v) · [Register and memory return](sym/masks/MaskCall.v) · [Shared trust boundary](../README.md#shared-audit-surface)

## Basic blocks and machine state

A program contains addressed blocks, straight-line vector fragments and
explicit padding. A block body lists core instructions and references to
fragments. Its terminator is one core control-flow instruction, or none
(`Next`). Names such as `Mov32`, `CallRel32`, `JneRel8` and `Ret` are
definitions that build the core instruction. `image` encodes a program in
layout order with the core encoder. `valid_program`
checks operand ranges, contiguous block addresses, and that every static
target and fallthrough starts a block. [Program and encoder](sym/assembly/ProgramLayout.v)

`IntelSyntax.v` lets a Coq program use Intel mnemonics and named registers.
`ops[ ... ]` denotes a scalar block body, `vecs[ ... ]` a vector instruction
list, and `ends[ ... ]` a terminator. A local label denotes a byte address.
An ending such as `CallTo target` is a terminator that waits for the address
of its own end. `assemble` resolves each call or jump relative to the end of that
instruction. The native control-flow probe uses this notation. [Intel notation](sym/assembly/IntelSyntax.v) · [Assembler](sym/assembly/Assembly.v) · [Control-flow probe](tests/Control.v)

`step` executes one block on the program counter, GPRs, zero flag, ZMM
registers and memory. A call pushes a return PC to stack memory and a return
pops it. `returns` means a finite sequence of these steps reaches the external
caller. `path_returns` lets a proof compute the control path and effective
addresses once for arbitrary vector values. For pow2, double4, cached addition
and scalar reduction, `RegionRun.byte_run_with_access` uses the recorded path
and byte-level guarantees to prove that each decoded fetch, operand read
and store fits the routine's permissions. [Execution semantics](sym/regions/Blocks.v) ·
[Core refinement](sym/README.md#region-based-routines)

`execution_memory_frame` proves that every finite execution preserves each
vector cell without write permission and each return-address slot outside
the layout's permitted slots. [Execution properties](sym/regions/ExecutionProperties.v)

`record_path_sound` relates an ordered trace of vector effects, calls and
returns to the executed path. `replay_agrees` proves that the vector and
return-slot views agree with one little-endian byte memory when they agree
at entry and each writable cell is disjoint from every other tracked cell.
`replay_frame` proves that every byte outside the trace's write footprint
keeps its entry value. [Memory events](sym/regions/MemoryTrace.v) · [Byte memory](sym/regions/FlatMemory.v)

`state_words` requires unsigned 64-bit integer GPR values, all eight lanes of
the vector registers, and the vector memory values. `step_preserves_words`
and `execution_preserves_words` prove preservation; `recorded_prefix_words`
covers the intermediate vector effects within blocks. Symbolic pointers and
PCs retain their separate region/placement interpretation. [Word bounds](sym/regions/WordBounds.v)

`read_word` reconstructs a qword from eight little-endian bytes.
`read_word_encoded` returns the encoded integer modulo `2^64`, while
`read_word_exact` proves equality for a bounded word. `agrees_read_vector`
therefore turns byte agreement into exact logical loads. The converse
round trip constructs a matching logical data view directly from any valid
byte array. Word/vector stores and saved return words have corresponding
read-back lemmas, and replay preserves byte bounds. [Byte decoding proofs](sym/regions/ByteMemory.v)
Both certificates use these results to construct concrete entries and
state their arithmetic results on output bytes. [Pow2 concrete ABI proof](../crate/pow2/coq/Pow2Bytes.v) · [Double4 concrete ABI proof](../crate/double4/coq/Double4Bytes.v)

`aligned_region_and` proves that clearing the low six bits of a concrete
address equals alignment of its relative offset when the region origin is
64-byte aligned. The path theorem asks for that only where it is used:
`aligned_path` requires an aligned origin for the region RSP names at each
`AlignRsp64` the walk executes. `stack_aligned` reduces it to one origin for
a program whose RSP and RBP stay in one region, which `keeps_stack` checks
on the instruction list, and `align_free` discharges it for a program
without the instruction. Double4 and cached addition need an aligned origin
for their stack frame only, in all four SysV padding cases; their point and
cache buffers may be unaligned. `SavedWord` stack entries hold saved RBP qwords in the same
memory as return addresses; they are never executable PCs. [Alignment](core/theory/Alignment.v)

The model tracks relocatable byte offsets. The supplied memory layout
distinguishes read-only vectors, writable vectors and individual return
qwords. Vector accesses must start at a 64-byte cell boundary relative to
the region origin. Its physical base can be unaligned except for the region
RSP points into when `AlignRsp64` runs. The scalar subset
models the zero flag written by `DEC`. Stack-pointer arithmetic and alignment make ZF
unknown, and executing `JNE` requires a known ZF. [State and permissions](sym/regions/MachineState.v) · [Intel instruction reference, Vol. 2](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)

## Auditing individual writes

A write event gives the instruction address and the exact byte interval and
contents written. It records a store even when the destination already contains
those bytes. Masked qword stores emit only enabled lanes. Check the instruction
semantics that emit the events and the theorem relating their replay to the
existing interpreter. The plain block, packed SIMD and scalar interpreters have
different instruction subsets. The scalar decoder fails on an unsupported
encoding. Its vector-move decoder checks the full candidate instruction against
the shared encoder. The straight-line frame theorem derives byte bounds for
each executed store from its decoded operands and the incoming RSP.
[Vector decoder](sym/assembly/VectorMoves.v) · [Frame theorem](sym/cursors/FrameInstructions.v) · [Write events](core/theory/WriteTrace.v) · [Block execution](sym/regions/BlockWrites.v) ·
[Packed SIMD](sym/packing/PackedWrites.v) · [Scalar execution](sym/cursors/ScalarBytes.v)

A completed call trace lists the caller's own stores, including the
return-address push of each call, then the child's stores and the
continuation's. `lend` widens a child's confined region to its caller's.
[Call traces](sym/cursors/CallerRun.v) · [Same-value write control](tests/WriteFootprints.v)

## Run the conformance suite

Run these commands from this directory with Python 3, `coqdep` and `coqc` on
`PATH`. The native backend also needs a C compiler with an AVX-512-capable
assembler. Select one case with `--case` and its stable ID.

```sh
python3 -B tests/run.py --backend model
python3 -B tests/run.py --backend native --case arithmetic/mul-wrap-boundary
python3 -B tests/run.py --backend native --probe mixed
python3 -B tests/run.py --backend native --probe prologue
python3 -B tests/run.py --backend native --probe aligned
python3 -B tests/run.py --backend native --differential 400 --seed 7
```

For `xed` or `all`, set `XED_KIT` to a static Intel XED kit. To build one in a
new directory, use the script below with Git, Python 3 and a C toolchain.
It fetches pinned revisions of XED and mbuild.

```sh
export XED_KIT="$PWD/../xed-kit"
tests/xed/build-kit.sh "$XED_KIT"
python3 -B tests/run.py --backend all --report fixed-report.json
python3 -B tests/run.py --backend all --random 1000 --seed 42 --report campaign-report.json
```

`--random N` adds N seeded cases, cycling through the modeled mnemonics.
`--cases FILE` replaces the default corpus with a JSONL file and can be
repeated. Successful reports retain every case's ID, operands, instruction
bytes, all 32 initial ZMM registers, memory input and optional expected result.
Defaults are expanded into explicit inputs, so the report can be replayed
without the original corpus or generator. Reports also retain the inputs
and bytes of any block probes that ran.

Reports distinguish `campaign_seeds` from `export_seeds`, using the provenance
recorded in each case. `--seed` affects only newly generated `--random` cases;
it does not describe imported inputs. Unrecorded seeds are left unknown.
Metadata includes case counts by mnemonic, the backend, CPU and microcode,
Coq, Python and C compiler versions, and SHA-256 digests of the complete
retained corpus, Coq sources and test harness, plus the XED library when used.

## Case format and replay

Each JSONL row has an `id` and an `instruction` array in Intel operand order.
Register operands use architectural register numbers. A load takes a ZMM
destination, GPR base and signed byte displacement.

| Case field | Meaning |
| --- | --- |
| `registers` | Optional map from ZMM number to eight unsigned 64-bit integers in low-to-high lane order. Register `r` defaults to lanes `8*r` through `8*r+7`. |
| `memory` | Required for a load. Supplies eight unsigned qwords at the effective address. |
| `expected` | Optional destination vector. Each checked-in case has one verified on an AMD EPYC 9555P. |
| `bytes` | Optional complete instruction encoding in hexadecimal. |
| `campaign_seed` | Optional seed used by the conformance runner to generate this case. |
| `export_seed` | Optional seed used by the release proof exporter to generate this case. |

Case readers must preserve all 64 bits of each JSON integer. A mismatch exits
nonzero and writes `machine-failure.json`, or the path supplied to `--failure`.
The vector failure record includes the initial ZMM registers, memory input, available bytes,
Coq result, expected and observed values, and run metadata. A block-probe failure records the program,
its bytes, the counts or seeds, and both observations. A `mixed` observation row contains the
seed, RCX, ZF, 256 register qwords in register and lane order, and the 24 memory qwords.
A `prologue` row contains the seed, RAX, RCX, the R8 frame offset, the 256
register qwords, 248 stack qwords and 32 qwords for each of the output and two inputs.
Replay accepts both failure records and complete successful reports
(`schema_version: 2`). It checks the retained corpus digest before running
a successful report, and reruns any recorded native block probes. Older
successful reports lack the inputs needed for replay and are rejected;
legacy failure records remain supported. Replay uses the recorded backend
by default. A repeated mismatch writes a sibling
`.replay.json` file unless `--failure` specifies another path.

```sh
python3 -B tests/run.py --replay machine-failure.json --failure replay-failure.json
python3 -B tests/run.py --replay campaign-report.json --report replay-report.json
```

## Build independently

From `verification/machine/`, build the core on its own, or add the symbolic proofs and conformance tests.

```sh
(cd core && coq_makefile -f _CoqProject -o Makefile && make)
(cd sym && coq_makefile -f _CoqProject -o Makefile && make)
(cd tests && coq_makefile -f _CoqProject -o Makefile && make)
coqchk -Q . Machine Machine.core.theory.StoreEvents Machine.sym.regions.RegionRun
```

A consumer of the core alone maps `core/` with `-Q /path/to/core Machine.core`.
A consumer of the whole model maps this directory with `-Q /path/to/model Machine` and
imports the interfaces with `From Machine Require Import sym.assembly.Instructions sym.regions.Blocks.`
