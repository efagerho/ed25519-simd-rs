"""Check the ZIP-215 callers and their cryptographic callees in one linked ELF."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parents[1]
sys.path.insert(0, str(VERIFY))
from evidence import write_evidence
from crate.post_hash.build import SHARED_FLAGS, compile_shared, load_callees, symbol_inputs
from proof_build import ED25519_FLAGS, check_object, compile_signature_equations, component_flags

DEPENDENCIES = {
    "radix16": ("Radix16", "Scalar"),
    "full_ladder": ("FullLadder", "StageRound", "LadderStep", "Double4", "CachedAdd"),
    "decompress_r": ("Decode", "Pow2"),
    "torsion": ("Torsion",),
}
ENTRIES = {"Candidate": "candidate", "Scatter": "scatter", "Decoded": "decoded"}
FLAGS = component_flags("zip215") + ED25519_FLAGS + SHARED_FLAGS + [arg for namespaces in DEPENDENCIES.values()
    for ns in namespaces for arg in ("-Q", ns, "Ed25519Simd." + ns)]


def inputs(elf, dest):
    return symbol_inputs(elf, dest, {k: "ed25519_simd_zip215_" + v for k, v in ENTRIES.items()})


def replay(elf, work, dependencies):
    work.mkdir(parents=True, exist_ok=False)
    compile_signature_equations(work)
    dest = work / "Zip215"
    dest.mkdir()
    symbols, modules = inputs(elf, dest)
    callees = load_callees(elf, work, dependencies, DEPENDENCIES, {})
    compile_shared(work, FLAGS)
    for module in (*modules, "Caller", "ScatterLanes", "ScatterTrace", "ScatterReturn", "ScatterMutation", "Binding", "Audit", "Object"):
        path = dest / (module + ".v")
        if module not in modules:
            shutil.copyfile(HERE / "coq" / path.name, path)
        subprocess.run(["coqc", *FLAGS, str(path.relative_to(work))], cwd=work, check=True)
    checks = check_object(work, FLAGS, "zip215")
    asm = VERIFY.parent / "src/wide/avx512ifma"
    write_evidence(elf, work, "zip215", checks, symbols + callees,
                   [asm / "zip215.S", asm / "point_encoding.inc"], FLAGS)
    print(f"Checked {checks['theorem']} against {elf}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--dependencies", type=Path, help="directory of audits from the same ELF")
    args = parser.parse_args()
    work = args.output.resolve()
    replay(args.elf.resolve(), work, (args.dependencies or work.parent / (work.name + "-dependencies")).resolve())
