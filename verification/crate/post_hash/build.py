"""Compile shared post-hash ABI and scalar-product proofs."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
SHARED_FLAGS = ["-Q", "PostHash", "Ed25519Simd.PostHash"]


def compile_shared(work, flags):
    (work / "PostHash").mkdir()
    for name in ("Staging", "Product", "Lanes"):
        source = Path("PostHash") / (name + ".v")
        shutil.copyfile(HERE / source.name, work / source)
        subprocess.run(["coqc", *flags, str(source)], cwd=work, check=True)
