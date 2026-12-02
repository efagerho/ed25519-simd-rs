# Core x86-64 machine

One architectural state, one instruction type, one encoder, one decoder and
one step function for the x86-64 and AVX-512 subset this repository uses.
The definitions depend only on other core modules and the Coq standard
library. The [theory directory](theory) contains their proofs.

| File | Contents |
| --- | --- |
| [Bits.v](Bits.v) | Truncation, sign extension, little-endian byte lists, register-number bit fields, and the qword lane operations that `Step.exec` and the symbolic evaluators share. |
| [State.v](State.v) | Named general registers, the state record, canonical reads, updates, and the memory policy. |
| [Instr.v](Instr.v) | The instruction type with structured operands, and `valid`. |
| [Encode.v](Encode.v) | `encode`: legacy (REX), VEX and EVEX encodings, ModRM, SIB and displacements. |
| [Decode.v](Decode.v) | A byte-reading parser that proposes a candidate, and `decode`, which accepts it only if `encode` reproduces the bytes. |
| [Step.v](Step.v) | `exec` for one instruction, `step` (fetch, decode, execute) and `run`. |
| [Access.v](Access.v) | Optional fetch and data-read permissions for the same decoder and instruction semantics. |

## State

`State.state` holds the absolute instruction pointer, sixteen general
registers named by the `gpr` type, ZMM registers as eight qword lanes each,
opmask registers `k0`–`k7` as bit functions, the zero and carry flags, and one
byte of memory per address. A flag is `None` when this model does not know
its value; an instruction that needs such a flag does not step.

The record stores raw integers. Every read goes through an accessor (`reg`,
`lane`, `kbit`, `byte`, `rip`) that reduces the stored value to its
architectural width. A value an instruction or a theorem observes is therefore
in range whatever was stored, and no well-formedness invariant has to be
carried alongside a state.

Record fields are functions, so two states are compared with `State.same`
(every canonical read agrees) and not with `=`. The machine cannot tell two
such states apart: `ReadDependence.step_same` and `run_same` prove that they
take the same steps, fail together and stay observably equal. Theorems in
[theory](theory) state their results on canonical reads for that reason.

## Memory permissions

`Step.run` checks each store through its policy. `Access.run` additionally
checks all bytes of the decoded instruction and all data operands declared by
`operand_reads`. The fetch permission covers the consumed encoding. The decoder
can inspect a fifteen-byte window because successful decoding is independent of
its suffix. Masked `VMOVDQU8` checks each enabled byte. Masked qword moves
and gathers check the eight bytes of each enabled lane. An aligned qword
move requires alignment only when at least one of its eight lanes is active. Some other vector loads require the whole source to be readable.
A successful checked run erases to the same state and step count on `Step.run`.
Coq proves for every instruction that its declared operands suffice to
determine its effect. For any checked run, changing the initial bytes outside
its fetch and read permissions preserves success, the instruction count, RIP,
registers, flags and the bytes inside those permissions. The caller can also
include output addresses among the bytes compared before and after the run.
An auditor still needs to compare the modeled operands and effects with x86
and check that the caller supplies accessible memory for the granted spans.
[Checked execution](Access.v) · [Erasure](theory/Permissions.v) · [Read dependence](theory/ReadDependence.v)

A decoded block can also establish a postcondition on the state it reaches.
Callers use it to carry pointers between blocks. For direct calls among
register-only arithmetic procedures, `RegisterCalls.balanced` checks a
bounded route against the linked bytes. It requires read access only to
the nested return slots, checks each return word in memory, and proves
the original stack pointer is restored. [Block contracts](theory/BlockAccess.v) · [Nested arithmetic calls](theory/RegisterCalls.v)

## Instructions

An `Instr.instr` value corresponds to exactly one byte encoding. Where the
architecture offers several encodings of one operation, the choice is part of
the value: a displacement is `NoDisp`, `Disp8` or `Disp32`, and an immediate
of the two-operand group records whether it is encoded in one byte, four
bytes, or the short accumulator form. The semantics ignore those choices.
`Encode.disp_for` picks the displacement an assembler would.

`Instr.valid` holds exactly for the values that have an encoding: register
numbers and immediates in range, and operand combinations the encoder
supports. The subset has 81 constructors covering the general
register moves and arithmetic, stack and control transfers, EVEX.512 qword
arithmetic with register, memory and broadcast sources and write masks,
byte-lane subtraction, unpacks, shuffles and broadcasts, qword rotation and
ternary logic, vector moves and masked stores, opmask instructions, and the
VEX forms on 256 and 128 bits.
Only CF and ZF are modeled, so only the conditions that read those two flags
(`b`, `ae`, `e`, `ne`, `a`) exist.

## Decoding by re-encoding

`Decode.candidate` is a tree whose nodes each read one byte. `decode` runs it
on the input and accepts the proposed instruction only if it is `valid` and
`encode` reproduces the consumed bytes. Two consequences:

- An accepted instruction is right by construction
  (`Basics.decode_sound`). The parser cannot make the decoder accept a wrong
  instruction; it can only fail to find one.
- A parser of this shape cannot look past the bytes it consumes, so bytes
  after the instruction never change the answer (`Basics.decode_app`).

[theory/RoundTrip.v](theory/RoundTrip.v) proves the parser complete:

```coq
Theorem decode_encode i tl :
  valid i = true -> decode (encode i ++ tl) = Some (length (encode i), i).
```

`encode_injective` and `decode_complete` follow. An encoding the encoder
never emits, such as a redundant REX prefix or a four-byte immediate where one
byte would do without the corresponding `immenc`, is rejected.

## Execution

`Step.step` reads fifteen bytes at RIP from the current memory, decodes them
and applies `exec`. Code is ordinary memory: a store into it changes what a
later fetch decodes. A step fails on bytes outside the subset, a misaligned
aligned access, a branch on an unknown flag, or a store the policy forbids.
The plain step reads total memory. `Access.step` additionally checks that each
instruction and source operand fits in 64-bit address space and that all
their bytes have the required execute or read permission.

`step` and `run` take a `State.policy`. A store that touches an address outside
`writable` makes the step fail. [theory/Policy.v](theory/Policy.v) proves that
a run under any policy is a run of the unchecked machine (`run_erase`), and
that it leaves every byte outside `writable` unchanged (`run_confined`).
`Step.run` and `Access.run` are the same iteration of their step functions, so
[theory/Runs.v](theory/Runs.v) proves composition and splitting once and both
machines name the instances `run_add`, `run_append` and `run_prefix`.
Because every prefix of a successful run is a successful run (`run_prefix`),
exhibiting one run under a policy establishes confinement of every store at
every intermediate state, including stores of a value already present.
`State.open` permits every store.

## Proving things about a program

[theory/Program.v](theory/Program.v) is for proofs that step through code.
`loaded s a text` says the bytes of `text` are in memory at `a`.
`step_loaded` then turns a step at offset `off` into the execution of whatever
`decode (skipn off text)` returns, and the `stepping` tactic computes that
instruction and its length with `vm_compute`, so a proof does not list
instructions or their lengths. The caller still states the state after each
step. `listing` returns the whole disassembly. The component proofs in this
repository use the decoded-block rules below and not this tactic.
[Worked example](../tests/CoreProgram.v)

For a straight-line fragment, `Access.checked_path` records the data reads
and the actual `Step.exec` transitions. `Access.path_runs` turns this
certificate and the loaded instruction bytes into an `Access.run`, checking
fetch permissions across the fragment. The SHA-512 partial-row proof uses it
with a readable range of zero to 63 bytes and a policy forbidding every store.
[Permission theorems](theory/Permissions.v) · [Straight-line block rule](theory/StraightLine.v) · [SHA-512 partial rows](../../crate/sha512_challenge/coq/CoreTail.v)

[theory/Reads.v](theory/Reads.v) states what each canonical read returns after
each state update, as the rewrite database `reads`. It includes the read of
the register, lane or opmask just written, reads of a different one when the
inequality is immediate, `set_zf`, `set_low_byte`, and bytes inside and outside
a `write_mem`.
[theory/Memory.v](theory/Memory.v) reads memory back: a load of stored bytes
returns the stored value, a store leaves other bytes alone, and a load from a
loaded image returns its bytes.

[theory/Images.v](theory/Images.v) connects an instruction decoded from a
relocated symbol to the bytes fetched from live memory. A store policy that
excludes every image preserves that connection at every step.

[theory/BlockWalk.v](theory/BlockWalk.v) follows decoded instructions through
fallthrough, jumps, loops, calls and returns. It evaluates instructions using
`Step.exec` on the live registers and memory under the supplied policy.
`routine_sound` gives the corresponding `Step.run`, its exact instruction
count, and the caller's return address and stack pointer. It applies when the
walk succeeds. Termination and arithmetic results for every valid input
require a routine-specific proof. For a caller that already proves a core
run, `BlockAccess.run_checked` recovers its decoded basic block from the
entry RIP and the immutable image. The caller supplies fetch permission for
the image and read permission for operands at their live addresses.
For a single symbol, `BlockAccess.run_symbol` takes its loaded bytes,
address bounds and entry offset directly. Its conclusion preserves the
instruction count and final state of the supplied run.
[Permission theorem](theory/BlockAccess.v) · [Loop and call example](../tests/BlockWalk.v)

To prove a block from scratch, the tactic `symbolic` in
[Symbolic.v](theory/Symbolic.v) steps a decoded block on a symbolic state.
It builds the permission-checked `Access.run`, rewrites each read of the
final state into reads of the entry state, and discharges read permissions
and store-policy membership from region facts in the context. `walk_run` is
the rule it rests on; `run_call` composes a callee's checked run under the
caller's permissions and store policy, and `run_outside` gives the bytes a
run leaves unchanged. Values, confinement and reads come from one walk.
[Tail-copy loop](../../crate/verify_batch/coq/TailCopyNative.v)

## What is and is not checked

- `decode_encode`, `decode_sound`, `run_erase` and `run_confined` are
  kernel-checked and closed under the global context.
- The conformance suite fetches, decodes and executes its vector corpus on
  this machine and compares the bytes with Intel XED and the results with
  hardware. [Oracle](../tests/model/Oracle.v) ·
  [How the model is checked](../README.md#how-the-model-is-checked)
- All eleven native block probes also execute their full instruction streams with this core. [Block observations](../tests/CoreProbes.v)
- The differential comparison executes single instructions of every constructor
  except the control transfers on this core and on the CPU from the same whole
  state, including the carry flag. [Entry state](../tests/Differential.v)
- Every component proof states its blocks as permission-checked runs of this
  core. The tactic `symbolic` steps the decoder and `Step.exec` directly, and
  the region, lane and block interpreters prove the core run they describe. [Symbolic proofs](../sym/README.md)
- The semantics are handwritten from the Intel SDM. Agreement with an
  independent x86 specification remains open. The model covers sequential
  execution. Its architectural boundary is documented in the [shared audit guide](../../README.md#shared-audit-surface).

## Build

```sh
coq_makefile -f _CoqProject -o Makefile
make
```

A consumer maps this directory with `-Q /path/to/core Machine.core`.
