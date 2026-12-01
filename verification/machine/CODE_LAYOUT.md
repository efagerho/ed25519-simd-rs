# Machine model file layout

Start with the core's [state](core/State.v), [decoder](core/Decode.v) and
[step function](core/Step.v). For a theorem stated on a specialized
interpreter, the [refinement guide](sym/README.md) describes its
connection to the core. Native probes check the observed hardware behavior.

## Core machine

| File | Contents |
| --- | --- |
| [core/](core/README.md) | State, instruction type, encoder, decoder and step function, with no proofs and no dependency on the files below. |
| [ByteRanges](core/theory/ByteRanges.v) · [SysV](core/theory/SysV.v) | Flat byte ranges, little-endian words and the SysV return contract. |
| [StoreEvents](core/theory/StoreEvents.v) · [WriteTrace](core/theory/WriteTrace.v) | Exact ordered stores derived from the core transition and their effect on bytes. |
| [Trace](sym/Trace.v) · [RegionResult](sym/regions/RegionResult.v) | Finite symbolic traces and the arithmetic and frame obligations for region-based routines. |
| [core/theory/Basics.v](core/theory/Basics.v) | Canonical reads, the parser monad, decoder soundness and stability under appended bytes. |
| [core/theory/RoundTrip.v](core/theory/RoundTrip.v) | `decode_encode`: decoding inverts encoding for every valid instruction. |
| [core/theory/Runs.v](core/theory/Runs.v) | Iteration of a partial step function: composition, splitting and weakening, shared by `Step.run` and `Access.run`. |
| [core/theory/Policy.v](core/theory/Policy.v) | A run under a memory policy is a run of the unchecked machine and leaves every other byte unchanged. |
| [core/theory/Program.v](core/theory/Program.v) | `loaded`, `step_loaded` and the `stepping` tactic: step through loaded code with the instruction computed by the decoder. `listing` disassembles a text. |
| [core/theory/Images.v](core/theory/Images.v) | Relocated symbol images, instruction fetch, literal loads and image preservation across confined runs. |
| [core/theory/ImageMemory.v](core/theory/ImageMemory.v) | Constructs flat byte memory for disjoint linked images at a common load bias. |
| [core/theory/MaskedStore.v](core/theory/MaskedStore.v) | Proves the exact bytes changed by each enabled qword lane of a masked store. |
| [core/theory/BlockWalk.v](core/theory/BlockWalk.v) | Executes decoded basic blocks and follows nested calls to a checked return on the core. |
| [core/theory/Search.v](core/theory/Search.v) | Searches a guarded core execution, distinguishes a stopped CPU from exhaustion of the instruction budget, and proves reachability or exclusion of the requested state predicate. |
| [BranchTree.v](core/theory/BranchTree.v) | Computes a direct-branch tree from symbol bytes and proves a permission-checked run on the selected path. |
| [core/theory/BlockAccess.v](core/theory/BlockAccess.v) | Checks every byte fetched from a decoded image and each data operand on the state that executes it. |
| [core/theory/Symbolic.v](core/theory/Symbolic.v) | Steps a decoded block on a symbolic core state with the tactic `symbolic`: builds the checked run, rewrites reads, discharges read and store permissions; rules for sequencing and calls. |
| [core/theory/RegisterCalls.v](core/theory/RegisterCalls.v) | Follows direct calls in register-only arithmetic. Each nested RET checks its concrete stack word and restores the caller’s stack pointer. |
| [core/theory/ReadDependence.v](core/theory/ReadDependence.v) | Proves that changing bytes outside a checked run’s read and fetch permissions preserves every architectural result visible to the caller. |
| [core/theory/GuardedRun.v](core/theory/GuardedRun.v) | Composes runs with stronger read and fetch permissions under a shared input condition. |
| [sym/regions/RegionAccess.v](sym/regions/RegionAccess.v) | Maps region-relative vector operands and live stack slots to checked core reads, including memory operands inside IFMA fragments. |
| [sym/assembly/Kernel.v](sym/assembly/Kernel.v) | Connects each decoded straight-line vector fragment to its per-lane arithmetic on actual register and memory inputs. |
| [sym/regions/Buffers.v](sym/regions/Buffers.v) and [sym/regions/Operations.v](sym/regions/Operations.v) | Relate loads, stores, captured vector operands and scalar operations to the physical registers and byte memory. |
| [sym/regions/Transfers.v](sym/regions/Transfers.v) | Connects conditional branches, calls, pushes, pops and returns to the live core stack. |
| [sym/cursors/CallerRun.v](sym/cursors/CallerRun.v) and [sym/cursors/CursorRun.v](sym/cursors/CursorRun.v) | Decode a linked caller, check its stack reads and compose permission-checked child returns on the same CPU. |
| [sym/regions/RegionRun.v](sym/regions/RegionRun.v), [sym/regions/RegionABI.v](sym/regions/RegionABI.v) and [sym/regions/RegionCalls.v](sym/regions/RegionCalls.v) | Lift a returning region trace and its ABI proofs to a policy-confined core run. Match the exact returned CPU to the caller, including volatile registers and live opmasks. |
| [Symbolic proof families](sym/README.md) | The state relation, the instruction correspondence, and the simulation theorems from the byte-level interpreter, the opmask evaluators and the masked and predicate block interpreters to the core. |

[LocatedBlock](core/theory/LocatedBlock.v) proves a fetched run for a partial evaluator with RIP-relative operands. [StraightLine](core/theory/StraightLine.v) composes local instruction refinements while preserving the bytes of the remaining code. [BitWords](core/theory/BitWords.v) proves bounds, lane extraction, zero extension and concatenation for the bit packing shared by opmask instructions and symbolic circuits. [Octets](core/theory/Octets.v) proves the little-endian byte and qword conversions.

## Instructions

| File | Contents |
| --- | --- |
| [Instructions.v](sym/assembly/Instructions.v) | The vector-kernel forms of the core instruction type: one constructor function per form, the form and operand check (`encodable`), and per-lane execution (`bits`, `run`). |

## Programs and execution

To compose a callee with the caller’s next instructions, start at the cursor
produced by `CALL`. Its log already includes the return-address push. Prove
the callee’s return from that cursor and resume at the saved address. Use `Composition.option_result` for
a caller block with a deterministic result. `Composition.sequence` passes
each permitted result to the next proof.

| File | Contents |
| --- | --- |
| [IndexedLoad.v](sym/assembly/IndexedLoad.v) and [IndexedLoads.v](sym/packing/IndexedLoads.v) | Name the core instructions of scalar and indexed vector loads and evaluate register-only/load blocks against incoming byte memory. The access log records each full operand width. |
| [MaskedWords.v](sym/masks/MaskedWords.v) | Encodes and executes qword arithmetic and per-lane opmask operations with register or RIP-relative broadcast sources. |
| [Packed.v](sym/packing/Packed.v) | Names the core instructions for unmasked qword and byte operations on registers and RDI-relative rows, and executes them on delayed expressions. Byte selection and the store overlay give the final flat-byte result. |
| [ProgramLayout.v](sym/assembly/ProgramLayout.v) | Names the core instructions of block bodies and terminators. Defines blocks, shared vector fragments, and padding. `image` emits the core encoding of each instruction. `valid_program` checks encodability, contiguous layout, and static control-flow targets. |
| [Assembly.v](sym/assembly/Assembly.v) | Assembles addressed source blocks into a program. Collects vector fragments and computes call and jump displacements relative to the end of the instruction. |
| [IntelSyntax.v](sym/assembly/IntelSyntax.v) | Coq notation for register names, memory operands, scalar and vector instructions, and named branch targets. Exposes `assemble` to listings that import the notation. |
| [MachineState.v](sym/regions/MachineState.v) | Region-relative pointers, vector-cell and return-slot permissions, PC, GPRs, ZF, ZMM registers, and memory. Defines the control and data components of `state` and their accessors. |
| [Blocks.v](sym/regions/Blocks.v) | Executes block bodies and terminators, produces stack events with each transfer, applies vector and memory effects, and defines `step`, `reaches`, and `returns`. Proves that a successful `path` witnesses a return and that the returned state is unique. Also exposes the layout and state definitions through `Machine.sym.regions.Blocks`. |

## Execution proofs

| File | Contents |
| --- | --- |
| [Dependencies.v](sym/regions/Dependencies.v) | Tracks which registers and loads can influence a vector result. Proves agreement on selected outputs and preservation of untouched registers. |
| [Cutpoint.v](sym/cursors/Cutpoint.v) | Runs to the first matching state and relates the exact register, memory and ordered write result to ordinary instruction execution. A verified symbol exit covers every successful prefix fetched from memory. |
| [CursorSegment.v](sym/cursors/CursorSegment.v) | Lifts decoded instructions into a cursor with a valid machine state and an exact local store history. The caller supplies the mapped image and the permitted write region. |
| [StoreHistory.v](sym/cursors/StoreHistory.v) | Tracks a write suffix, composes footprints and rejoins a callee’s local log to its caller’s log. |
| [RegisterSpill.v](sym/cursors/RegisterSpill.v) | Relates a sequence of register pushes to saved stack words and proves which bytes it preserves. |
| [Composition.v](sym/cursors/Composition.v) | Sequences proofs that a phase has an outcome and every permitted outcome meets its postcondition. It also accepts deterministic instruction blocks. |
| [StackFrame.v](core/theory/StackFrame.v) | Proves that the call instruction and a callee with a bounded stack footprint preserve disjoint byte ranges and little-endian reads, including the caller’s return word. |
| [ExecutionProperties.v](sym/regions/ExecutionProperties.v) | Proves memory preservation outside permitted writes. |
| [MemoryTrace.v](sym/regions/MemoryTrace.v) | Uses the common execution traversal to record vector effects and transfer events. Relates the trace to block execution and checks the order and addresses of live returns. |
| [FlatMemory.v](sym/regions/FlatMemory.v) | Replays vector stores and saved PCs in one little-endian byte memory. Proves agreement with tracked logical cells and preservation of every byte outside the write footprint. |
| [PackedMemory.v](sym/packing/PackedMemory.v) | Proves that each in-bounds packed row store implements a 64-byte flat-memory write, including a second store to the same row. |
| [WordBounds.v](sym/regions/WordBounds.v) | Unsigned qword invariants for scalar integer values, vector registers and memory. Proves preservation by instructions, blocks, executions and recorded vector-effect prefixes. |
| [VectorBuffer.v](sym/regions/VectorBuffer.v) | Qword indexing of logical vector memory and its eight-lane projection. |
| [ByteMemory.v](sym/regions/ByteMemory.v) | Little-endian byte decoding, exact word/vector read-write round trips, and construction of bounded logical data from bytes. Turns serialization agreement into exact reads and proves replay preserves byte bounds. |
| [Lane.v](sym/regions/Lane.v) | Exact lane projection of vector effects and preservation of qword bounds, parameterized by the program. |
| [MemoryGeometry.v](sym/regions/MemoryGeometry.v) | Region-relative vector alignment, disjointness, and reflected region-membership checks. |
| [MemoryCoverage.v](sym/regions/MemoryCoverage.v) | Checked vector-write coverage implies initialization of every byte in the output region. |
| [ByteExecution.v](sym/regions/ByteExecution.v) | Shared trace-frame and concrete-memory lifting proofs, including prefix reads, caller-byte preservation, and every stack pop. |
| [ScalarRefinement.v](sym/cursors/ScalarRefinement.v) | Sign-extension identities and qword wraparound rewrites used by the caller proofs. Re-exports `WordSemantics`. |
| [Alignment.v](core/theory/Alignment.v) | Relates clearing six low address bits to relative pointer alignment at a 64-byte-aligned region origin. |

## Conformance tests

| File | Contents |
| --- | --- |
| [tests/run.py](tests/run.py) | Command-line runner for Coq, Intel XED, and native comparisons. Selects cases and block probes, retains complete inputs in reports, and replays successful reports or failure records. |
| [tests/case_data.py](tests/case_data.py) | Case schema, mnemonic operand forms, register initialization, and seeded random case generation. |
| [tests/overflow.py](tests/overflow.py) | Generates arithmetic and IFMA boundary cases and all 256 immediate shift counts, with expected values computed in Python. |
| [tests/Operands.v](tests/Operands.v) | Coq regression examples for load encodings, minimum signed displacement encoding, and operand order. |
| [tests/Representation.v](tests/Representation.v) | Regressions for noncanonical word rejection, high-bit little-endian decoding, unaligned vector writes and adjacent-byte preservation. |
| [tests/Countdown.v](tests/Countdown.v) | Proves a countdown loop and a nested call for every positive 32-bit count, including both return addresses, stack restoration and the exact write log. |
| [tests/Control.v](tests/Control.v) | Mnemonic call/return and conditional-branch probe, predicted scalar observations, and invalid control-flow and stack-access examples. |
| [tests/Mixed.v](tests/Mixed.v) | Mnemonic loop combining vector arithmetic, load/store, and a scalar branch. Defines the initial state, memory permissions, and final observations. |
| [tests/Prologue.v](tests/Prologue.v) | Stack and buffer probe for scalar moves, broadcasts, address calculations, vector loads and stores, and upper-lane clearing. |
| [tests/Aligned.v](tests/Aligned.v) | Aligned-frame probe for saved RBP, register copies, restricted sign-extended imm32 moves, all four SysV stack padding cases and two nested calls. |
| [tests/CallerForms.v](tests/CallerForms.v) | Compares a program's scalar and control-flow forms with those exercised by the native probes. |
| [tests/CoreProgram.v](tests/CoreProgram.v) | A straight-line program on the core machine, disassembled by `listing` and stepped with `stepping`. |
| [tests/model/Oracle.v](tests/model/Oracle.v) | Computes one instruction's encoded bytes and destination lanes, by one step of the core machine, and requires the older lane evaluator to give the same answer. Proves preservation of other registers and formats numeric results for the runner. |
| [tests/model/backend.py](tests/model/backend.py) | Builds the Coq modules, evaluates batches of instruction cases and whole-program probes, and reads back their predictions. |
| [tests/Differential.v](tests/Differential.v) | A seeded whole-machine entry state, one `Step.step` on an instruction's own bytes, and the entries of the observation that the step changed. |
| [tests/differential.py](tests/differential.py) | Draws valid operands and an entry state for each constructor that falls through, runs the Coq step and the CPU, and compares every register, opmask, modeled flag and data byte. |
| [tests/native/differential.S](tests/native/differential.S) · [tests/native/differential.c](tests/native/differential.c) | Loads a complete register state, enters the instruction bytes and captures the state they leave; reports a fault and continues. |
| [tests/xed/build-kit.sh](tests/xed/build-kit.sh) | Builds a static Intel XED kit from pinned XED and mbuild revisions. |
| [tests/xed/decode.c](tests/xed/decode.c) | Decodes supplied bytes with Intel XED and reports instruction length, operands, addressing, and EVEX attributes. |
| [tests/xed/backend.py](tests/xed/backend.py) | Builds and invokes the XED driver and constructs the expected decoded fields for each typed instruction. |
| [tests/native/backend.py](tests/native/backend.py) | Builds instruction wrappers and block probes, checks their machine bytes, and collects observations from a child process pinned to one CPU. |
| [tests/native/probe_main.c](tests/native/probe_main.c) | Shared block-probe executable entry point. Prints the linked probe bytes or runs the observations for supplied inputs. |
| [tests/native/control.S](tests/native/control.S) | Assembly counterpart of the Coq control probe and wrapper that captures RAX, RCX, and ZF and checks stack restoration. |
| [tests/native/control.c](tests/native/control.c) | Supplies each initial RCX to the control wrapper and prints its observations. |
| [tests/native/mixed.S](tests/native/mixed.S) | Assembly counterpart of the Coq mixed loop and wrapper that loads and captures the ZMM registers, records RCX and ZF, and checks the stack. |
| [tests/native/mixed.c](tests/native/mixed.c) | Seeds registers and an unaligned memory buffer, invokes the mixed wrapper, and prints the registers and three memory cells. |
| [tests/native/prologue.S](tests/native/prologue.S) | Assembly counterpart of the stack and buffer probe. Switches to a private stack and snapshots registers before returning to C. |
| [tests/native/prologue.c](tests/native/prologue.c) | Initializes the private stack, registers and three guarded buffers, and reports the observed qwords. |
| [tests/native/aligned.S](tests/native/aligned.S) | Assembly counterpart of the aligned-frame probe and wrapper that captures registers and stack words. |
| [tests/native/aligned.c](tests/native/aligned.c) | Initializes private stack alignments, checks guards and prints the aligned probe's observations. |

### Fixed input files

| File | Cases |
| --- | --- |
| [tests/cases/arithmetic.jsonl](tests/cases/arithmetic.jsonl) | Qword addition overflow, subtraction underflow and aliasing, and multiplication truncation and wraparound. |
| [tests/cases/ifma.jsonl](tests/cases/ifma.jsonl) | Accumulator wraparound, discarded upper operand bits, and an aliased accumulator. |
| [tests/cases/logic.jsonl](tests/cases/logic.jsonl) | Self-XOR, XOR of distinct sources, and AND with an aliased destination. |
| [tests/cases/move.jsonl](tests/cases/move.jsonl) | Register copies and loads across base registers and displacement boundaries. |
| [tests/cases/shift.jsonl](tests/cases/shift.jsonl) | Left and right shifts by 0, 1, 63, 64, and 255. |

## Build and documentation

| File | Contents |
| --- | --- |
| [sym/_CoqProject](sym/_CoqProject) | Maps this directory to the Coq namespace `Machine` and lists the model and refinement modules to build. [core/_CoqProject](core/_CoqProject) and [tests/_CoqProject](tests/_CoqProject) build the core machine and the conformance programs as separate projects. |
| [README.md](README.md) | Model scope, theorem summaries, conformance coverage, and commands for building, testing, and replaying a case. |
| [CODE_LAYOUT.md](CODE_LAYOUT.md) | This file index. |

[LinkedCalls.v](sym/cursors/LinkedCalls.v) executes straight-line linked callers on concrete registers and byte memory. It decodes relative call displacements and connects return states to the block interpreter and its recorded writes. [KnownRegisters.v](sym/regions/KnownRegisters.v) proves that successful block execution preserves representability of the entry registers.

[SysV.v](core/theory/SysV.v) defines the callee-saved GPRs and stack restoration. [LinkedCalls.v](sym/cursors/LinkedCalls.v) projects these guarantees to concrete registers and proves which caller bytes survive a call, including the write made by pushing its return address.

## Additional source modules

| Subject | Modules |
| --- | --- |
| Instruction representation and encoding | [Bits](core/Bits.v) · [Instr](core/Instr.v) · [Encode](core/Encode.v) |
| Fetch and data-read permissions, erasure to the core and negative tests | [Access](core/Access.v) · [Permission theorems](core/theory/Permissions.v) · [Boundary cases](tests/Access.v) |
| Register and memory reads, nested calls and weakening store policies | [Reads](core/theory/Reads.v) · [Memory](core/theory/Memory.v) · [Calls](core/theory/Calls.v) |
| Execution cursors, routes and store traces | [FrameInstructions](sym/cursors/FrameInstructions.v) · [InstructionRoute](sym/cursors/InstructionRoute.v) · [LinkedRun](sym/cursors/LinkedRun.v) · [LocatedEvents](sym/regions/LocatedEvents.v) · [RegionCursor](sym/regions/RegionCursor.v) · [MappedFetch](sym/cursors/MappedFetch.v) · [ScalarBytes](sym/cursors/ScalarBytes.v) · [StoreInstructions](sym/cursors/StoreInstructions.v) · [LaneTrace](sym/regions/LaneTrace.v) · [TraceEquivalence](sym/regions/TraceEquivalence.v) |
| Call history, store permissions and execution | [StoreEvents](core/theory/StoreEvents.v) · [CallerRun](sym/cursors/CallerRun.v) |
| Byte writes and confinement for region, packed and row stores | [WriteTrace](core/theory/WriteTrace.v) · [BlockWrites](sym/regions/BlockWrites.v) · [PackedWrites](sym/packing/PackedWrites.v) · [RowWrites](core/theory/RowWrites.v) |
| Vector moves and scalar-register lane operations | [QwordRegister](sym/assembly/QwordRegister.v) · [VectorMoves](sym/assembly/VectorMoves.v) |
| Symbolic expression language | [WordExpressions](../arithmetic/x86/WordExpressions.v) |
| Byte-decoded mask paths, returned circuits and soundness | [Circuit](sym/Circuit.v) · [Circuit facts](sym/CircuitFacts.v) · [Walk](sym/Walk.v) · [WalkSound](sym/WalkSound.v) · [Wires](sym/Wires.v) |
| State relation, instruction simulations and lifted executions | [Correspond](sym/cursors/Correspond.v) · [Related](sym/cursors/Related.v) · [StateView](sym/cursors/StateView.v) · [BlockPipeline](sym/packing/BlockPipeline.v) · [ScalarSim](sym/cursors/ScalarSim.v) · [VectorSim](sym/cursors/VectorSim.v) · [StepSim](sym/cursors/StepSim.v) · [FetchSim](sym/cursors/FetchSim.v) · [FetchAccess](sym/cursors/FetchAccess.v) · [ScalarRun](sym/cursors/ScalarRun.v) · [CoreWrites](sym/cursors/CoreWrites.v) · [CursorPath](sym/cursors/CursorPath.v) · [CursorProgram](sym/cursors/CursorProgram.v) · [MaskCall](sym/masks/MaskCall.v) · [MaskSim](sym/masks/MaskSim.v) · [BlockSim](sym/masks/BlockSim.v) · [MaskedWordsSim](sym/masks/MaskedWordsSim.v) · [MaskedWordsAccess](sym/masks/MaskedWordsAccess.v) · [IndexedSim](sym/packing/IndexedSim.v) · [IndexedAccess](sym/packing/IndexedAccess.v) · [PackedView](sym/packing/PackedView.v) · [PackedSim](sym/packing/PackedSim.v) |
| Core, traces and interpreter conformance fixtures | [BlockWalk](tests/BlockWalk.v) · [CallerSteps](tests/CallerSteps.v) · [CoreProbes](tests/CoreProbes.v) · [ControlFlow](tests/ControlFlow.v) · [ExportCases](tests/ExportCases.v) · [Filter](tests/Filter.v) · [Indexed](tests/Indexed.v) · [Mask](tests/Mask.v) · [MaskStores](tests/MaskStores.v) · [MaskedWordProbe](tests/MaskedWordProbe.v) · [PackedRows](tests/PackedRows.v) · [WriteFootprints](tests/WriteFootprints.v) |
| Mask operations and return circuits | [LowerVector](sym/masks/LowerVector.v) · [MaskPrograms](sym/masks/MaskPrograms.v) · [MaskTrace](sym/masks/MaskTrace.v) · [MaskTransfer](sym/masks/MaskTransfer.v) · [MaskedResult](sym/masks/MaskedResult.v) · [PredicateBlock](sym/masks/PredicateBlock.v) · [PredicateFlags](sym/masks/PredicateFlags.v) |
| Word bounds, byte memory and register preservation | [IndexedRegisterWords](sym/packing/IndexedRegisterWords.v) · [PackedRegisterWords](sym/packing/PackedRegisterWords.v) · [PreservedRegister](sym/cursors/PreservedRegister.v) · [ProjectionWords](sym/packing/ProjectionWords.v) · [ScalarByteMemory](sym/cursors/ScalarByteMemory.v) · [ScalarWords](sym/cursors/ScalarWords.v) · [WordSemantics](sym/cursors/WordSemantics.v) |
