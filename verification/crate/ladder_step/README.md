# Linked radix-256 ladder step

For each of eight lanes, the linked `ed25519_simd_ladder_step_ifma` wrapper
computes **`[256]P + [16]Odd + Base + Even`** when its inputs satisfy the limb
bounds and represent the named Edwards points. The result represents that
sum in XYZ in both modes. Full mode also produces a valid extended T.
Omitted-T mode writes zero to all five T vectors.

Public theorem in `Ed25519Simd.LadderStep`. [Statement](coq/Audit.v) · [Proof](coq/Object.v)

```coq
Object.assembled_ladder_step_correct : Audit.ladder_contract
```

The theorem runs the three linked symbols on one core CPU from the first
instruction through the wrapper’s RET. Every fetch is inside those symbols.
Every read is inside the point, staged caches, private stack or caller’s return
slot. Every store is inside the point or private stack. The run restores the
six SysV saved registers, advances RSP by eight, and returns to the address
read from the original stack. Bounded inputs suffice for the coordinate
formulas and reduced limb bounds. [Checked call and return](../../machine/sym/regions/RegionCore.v) · [Read and write regions](coq/Audit.v)

## What to audit

1. **The call targets.** Match the wrapper, double4 and cached-add addresses
   and bytes in the audit manifest to the same ELF. The caller maps those
   three symbols at a common load bias. The core decodes each CALL from the
   linked bytes, pushes its continuation and resumes from the callee’s RET.
   [Wrapper proof](coq/Wrapper.v) · [Callee contracts at the call sites](coq/CallSites.v) · [ELF extraction](audit.py)
2. **The caller and staging.** Compare `placement_ok` with the call in the outer assembly loop.
   RDI points to the in-place 1,280-byte point. RSI points to a separate
   3,520-byte buffer with projective Odd at offset 0, affine
   Base at 1,280, and projective Even at 2,240. RDX is the final T flag, zero
   or one. Check the stack allowance of up to 1,384 bytes below entry RSP,
   the loose XYZ bounds, and the 52-bit cache limbs. The assembly staging
   routine selects signed entries and transposes their limbs before this
   theorem starts. The staging theorem proves which source word occupies each
   row and lane of those three operands. The [full-ladder theorem](../full_ladder/README.md) composes all 32 pairs.
   [Staging theorem](../stage_round/README.md) · [Full ladder caller](../../../src/wide/avx512ifma/mul_s_base_minus_k_public.S) · [Assembly ABI](../../../src/wide/avx512ifma/ladder_step.S) · [Core entry witnesses](coq/NativeTests.v)
3. **The schedule and group meaning.** Read `result_value` and `group_result`
   against `ladder_sum`. Four doublings precede the Odd addition and four more
   precede the Base addition, giving the weights 256, 16, 1, 1. The Odd
   addition may omit T because the next doubling uses only XYZ. The Base
   addition must produce T for the Even addition. Check that the initial XYZ
   represents P with nonzero Z and that each cache represents its named point
   with one nonzero scale, equal to one for the affine Base.
   [Coordinate schedule](../../curve25519/Edwards.v) · [Group interpretation](../../curve25519/group/Representation.v) · [Composition of limb bounds](coq/Object.v)

Apply the [crate audit procedure](../README.md#what-to-audit) to all three
symbols. The [doubling](../double4/README.md#what-to-audit) and
[cached-addition](../cached_add/README.md#what-to-audit) guides cover the two
callee contracts used here.

## Check a release executable

Use an unstripped release executable built with `--features asm` and the
[verification toolchain](../README.md#build-and-audit).
The output directory must be new.

```sh
python3 -B verification/crate/ladder_step/audit.py "$ELF" --output "$AUDIT"
python3 -B verification/crate/ladder_step/mutations.py "$ELF" --audit "$AUDIT"
```

The first command extracts each symbol's bytes and address, checks the
two existing callee theorems in distinct Coq namespaces, compiles the
ladder theorem, and runs `coqchk` on its dependency closure. The audit
directory includes the generated sources, `LadderStep/LinkedBytes.v`, the two
callee byte literals, `assumptions.txt`, and `coqchk.log`.
The audit instantiates the public theorem on concrete input memory for
both T modes and all four supported stack alignments. A separate base-point
fixture checks the group interpretation in both modes. The linked RET probe
accepts an eight-byte return slot and rejects the same slot shortened by one byte. The second command checks
an unchanged control and four mutations. One swaps the odd and base operands
in the group claim while leaving the bytes and coordinate contract intact.
The other three change the linked bytes: the first call goes to the cached
addition, the base addition omits T, and the epilogue restores the wrong
register. Each is rejected by the wrapper proof.

## Proof boundaries

The wrapper proof steps the core over the linked wrapper bytes with the
symbolic tactic and checks every fetch, read and store against the
permissions and store policy of the public statement. At each CALL it
inserts the callee's own core contract, the `core_return` field of the
[doubling](../double4/coq/Audit.v) and [cached-addition](../cached_add/coq/Audit.v)
theorems, under the wrapper's permissions: the callee's code is one of the
three texts, its reads lie in the point, the staged caches or the private
stack, and its stores in the point or the stack below the wrapper's saved
slots. Between calls the proof keeps the saved slots, the argument copies in
RBX, R12 and R13 and every byte the policy excludes, so each staged operand is
read from the original memory. [Wrapper run](coq/Wrapper.v) · [Call sites](coq/CallSites.v)
The [public theorem](coq/Object.v) composes the five callee specifications
into the ladder formula, its limb bounds and its group meaning.

The hardware comparison includes the ladder differential and SysV ABI tests.
The [shared audit surface](../../README.md#shared-audit-surface) describes the
assumptions for applying the linked theorem to native execution.
