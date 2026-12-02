"""Check the Rust-facing SIMD-0376 theorem against one linked ELF."""
import argparse
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parents[1]
sys.path.insert(0, str(VERIFY))
from crate.signature_scalar.audit import READONLY_LITERALS as SCALAR_LITERALS
from crate.sha512_challenge.audit import READONLY_LITERALS as SHA512_LITERALS
from evidence import load_callees, proof_roots, symbol_inputs, write_evidence
from elf import symbol_bytes
from proof_build import ED25519_FLAGS, MASK_PROJECTS, compile_libraries, library_flags, stage_sources, write_project

NS = "Ed25519Simd.VerifyBatch"
ENTRIES = {
    "Strict": "ed25519_simd_verify_batch",
    "Point": "ed25519_simd_admissible_point",
    "Zip": "ed25519_simd_zip215_verify_batch",
}
DEPENDENCIES = {
    "prepare_chunk": ("PrepareChunk", "KeyTable", "SignatureScalar"),
    "zip215": ("Zip215", "PostHash", "Torsion", "Decode", "Pow2",
               "FullLadder", "StageRound", "LadderStep", "Double4", "CachedAdd", "Radix16", "Scalar"),
    "sha512_challenge": ("Sha512Challenge", "sha512"),
}
FLAGS = [*library_flags(), *ED25519_FLAGS, "-Q", "VerifyBatch", NS,
         *(arg for group in DEPENDENCIES.values() for ns in group
           for arg in ("-Q", ns, "SHA512" if ns == "sha512" else "Ed25519Simd." + ns))]


def table_inputs(elf, dest):
    # Rust mangles the linkage names. Require one read-only definition of the
    # crate's fully qualified static and check the exact size of its C layout.
    names = subprocess.check_output(["nm", "-S", "-C", "--defined-only", elf], text=True)
    symbols = []
    for label, name, rows, width in (("Identity", "IDENTITY_TABLE", 17, 20),
                                     ("Base", "BASEPOINT_TABLE", 273, 15)):
        symbol = "ed25519_simd::edwards::" + name
        hits = re.findall(rf"^([0-9a-fA-F]+) ([0-9a-fA-F]+) [rR] {re.escape(symbol)}$", names, re.M)
        if len(hits) != 1 or int(hits[0][1], 16) != 8 * rows * width:
            raise ValueError(f"unexpected read-only symbol or layout for {symbol}")
        pc = int(hits[0][0], 16)
        raw = symbol_bytes(elf, pc, 8 * rows * width, readonly_data=True)
        words = struct.iter_unpack("<" + "Q" * width, raw)
        with (dest / (label + "Table.v")).open("w") as f:
            f.write("From Coq Require Import List ZArith.\nImport ListNotations. Open Scope Z_scope.\n")
            f.write(f"Definition address : Z := {pc}.\nDefinition rows : list (list Z) := [\n")
            f.write(";\n".join("[" + ";".join(map(str, row)) + "]" for row in words) + "].\n")
        symbols.append((name, pc, raw))
    return symbols


def check_entries(work):
    master = f"{NS}.Production.assembled_verify_batch_correct"
    pc, text = f"{NS}.ZipBytes.address", f"{NS}.ZipBytes.symbol_bytes"
    mode = "Ed25519.Equations.Zip215"
    statement = f"{NS}.EntryContract.contract {NS}.StrictBytes.address"
    lines = [f"Require {NS}.Production.", f"Definition checked : {statement} := {master}.",
             "From Coq Require Import ZArith.",
             "Local Open Scope Z_scope.", f"Require {NS}.CoreMachine {NS}.Admission."]
    theorem = f"{NS}.CoreMachine.zip215_empty_batch_runs"
    expected = (f"forall (bias : Z) (c : Machine.core.State.state), "
                f"{NS}.Audit.caller_conditions {mode} bias {pc} {text} c -> "
                f"{NS}.Scatter.count c = 0%nat -> Machine.core.State.rip c = Machine.core.Bits.w64 (bias + {pc}) -> "
                f"{NS}.Audit.empty_execution (bias + {pc}) {text} c")
    lines.append(f"Definition checked_empty : {expected} := {theorem}.")
    # Check the two verdict branches and the instruction-level handoffs.
    handoffs = [f"{NS}.{name}" for name in (
        "Object.cofactored_kernel_correct", "AdmissionAccess.kernel_bound", "AdmissionHandoff.execute",
        "AdmissionInputs.prepared", "PointClassifier.classify", "AdmissionCall.resumes",
        "AdmissionEmpty.returns", "AdmissionImage.checked", "CoreMachine.noncanonical_batches_return",
        "CoreMachine.screened_batches_return", "BatchRun.one", "BatchRun.loop", "DecoderCore.window_done",
        "DecoderCore.screen", "FinishSetup.to_finish", "FinishPair.finished", "FinishNative.finish",
        "ReadyCore.window_done", "WindowNative.live_window", "CoreMachine.policy_helpers_decode",
        "ScalarCall.through_window", "HashNative.hashed", "ScoreNative.scored", "LadderNative.call",
        "ScatterNative.scattered", "ExitNative.scored",
    )]
    handoffs.append("Ed25519Simd.SignatureScalar.Object.assembled_signature_scalar_correct")
    # A tuple keeps every proof as a dependency, so Coq checks their union
    # without traversing the shared machine and arithmetic proofs repeatedly.
    members = ",\n  ".join("@" + name for name in ["checked", "checked_empty", *handoffs])
    lines.extend([f"Definition audited_theorems := (\n  {members}).",
                  "Print Assumptions audited_theorems."])
    checked = Path("VerifyBatch/Checked.v")
    (work / checked).write_text("\n".join(lines) + "\n")
    assumptions = subprocess.check_output(["coqc", *FLAGS, str(checked)], cwd=work, text=True)
    (work / "assumptions.txt").write_text(assumptions)
    if assumptions.splitlines() != ["Closed under the global context"]:
        raise ValueError(f"unexpected assumptions in batch theorems: {assumptions}")
    # Use Coq's conversion VM for the finite Edwards table check. The standalone
    # checker replays the complete dependency closure.
    command = ["coqchk", "-bytecode-compiler", "yes", *FLAGS, "-silent", NS + ".Checked"]
    with (work / "coqchk.log").open("w") as log:
        subprocess.run(command, cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
    return {"theorem": f"{master} : {statement}", "entrypoints": [f"{master} : {statement}"],
            "core_machine": [f"{theorem} : {expected}", *handoffs],
            "assumptions": assumptions.strip(),
            "coqchk": {"command": command, "exit_code": 0}}


def link_project_sources(work):
    """Edit checked-in modules in place while keeping ELF-derived inputs local."""
    roots = {**proof_roots(), "VerifyBatch": HERE / "coq"}
    for source in work.rglob("*.v"):
        directory, *rest = source.relative_to(work).parts
        checked_in = roots.get(directory, VERIFY / directory).joinpath(*rest)
        if checked_in.is_file():
            if source.read_bytes() != checked_in.read_bytes():
                raise ValueError(f"project source differs from {checked_in}")
            source.unlink()
            source.symlink_to(checked_in)


def replay(elf, work, deps, jobs, project_only=False):
    work.mkdir(parents=True, exist_ok=False)
    if project_only:
        stage_sources(VERIFY, work, MASK_PROJECTS)
    else:
        compile_libraries(work, projects=MASK_PROJECTS)
    stage_sources(VERIFY, work, ("ed25519",))
    dest = work / "VerifyBatch"
    shutil.copytree(HERE / "coq", dest)
    symbols, _ = symbol_inputs(elf, dest, ENTRIES)
    symbols.extend(table_inputs(elf, dest))
    callees = load_callees(elf, work, deps, DEPENDENCIES, {},
                          readonly_literals=SCALAR_LITERALS | SHA512_LITERALS, sources_only=True)
    if project_only:
        link_project_sources(work)
    write_project(work, FLAGS, sorted(work.rglob("*.v")))
    subprocess.run(["coq_makefile", "-f", "_CoqProject", "-o", "Makefile"], cwd=work, check=True)
    if project_only:
        print(f"Created editable Coq project in {work}")
        return
    subprocess.run(["make", "-s", "-j", str(jobs), "VerifyBatch/Production.vo", "VerifyBatch/CoreMachine.vo"],
                   cwd=work, check=True)
    checks = check_entries(work)
    src = VERIFY.parent / "src"
    write_evidence(elf, work, "verify_batch", checks, symbols + callees,
                   [src / "wide/avx512ifma/verify_batch.S", src / "verifier/driver.rs", src / "batch.rs"], FLAGS)
    print(f"Checked the Rust-facing SIMD-0376 batch theorem in {elf}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--dependencies", type=Path, help="directory of component audits from the same ELF")
    parser.add_argument("--jobs", type=int, default=4, help="maximum parallel proof compilations")
    parser.add_argument("--project-only", action="store_true",
                        help="prepare an editable _CoqProject with the linked ELF inputs")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    work = args.output.resolve()
    replay(args.elf.resolve(), work, (args.dependencies or work.with_name(work.name + "-dependencies")).resolve(), args.jobs, args.project_only)
