"""Require the public ZIP-215 theorem to reject changes to linked wrapper bytes."""
import argparse
from pathlib import Path
import shutil
import tempfile

from audit import FLAGS, inputs
from crate.post_hash.check_mutations import compile_module, mutate

# Original instruction bytes must occur exactly once within their symbol.
CASES = (
    ("omit candidate T", "candidate", "41 b9 01 00 00 00", "41 b9 00 00 00 00"),
    ("ignore input validity", "scatter", "41 20 c2", "41 08 c2"),
    ("scatter to the metadata pointer", "decoded", "4c 89 f6", "4c 89 ee"),
)


def check(elf, audit, work):
    for path in audit.iterdir():
        if path.is_dir() and path.name not in ("Zip215", "sources"):
            (work / path.name).symlink_to(path, target_is_directory=True)
    dest = work / "Zip215"
    shutil.copytree(audit / "Zip215", dest)

    def compile_local(name, reject=False):
        compile_module(work, FLAGS, "Zip215", name, reject)

    for description, suffix, old, new in CASES:
        mutated = work / "mutated"
        mutate(elf, mutated, "ed25519_simd_zip215_" + suffix, old, new)
        _, modules = inputs(mutated, dest)
        for name in (*modules, "Binding", "Audit"):
            compile_local(name)
        compile_local("Object", reject=True)
        print(f"Public ZIP-215 theorem rejected mutation: {description}", flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--audit", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="zip215-mutations-") as tmp:
        check(args.elf.resolve(), args.audit.resolve(), Path(tmp))
