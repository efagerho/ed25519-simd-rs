"""Require the ZIP-215 batch theorem to reject damaged code and an inverted verdict."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from audit import ENTRIES, FLAGS, table_inputs
from crate.post_hash.build import symbol_inputs
from crate.post_hash.check_mutations import compile_module, mutate
from elf import load_offset, symbol_bytes, symbol_extent
from evidence import sha256

NS = "VerifyBatch"
RETURN_SLOT = ("spill a table pointer into the caller return slot",
               "4c 89 84 24 a8 03 00 00", "4c 89 84 24 e8 03 00 00")
TRANSPOSE = ("interchange keys and message pointers", "62 f3 dd 48 43 c6 88", "62 f3 dd 48 43 c6 dd")
HASH_LENGTH = ("load SHA lengths from the message-pointer row",
               "62 f1 fe c9 6f 44 24 0b", "62 f1 fe c9 6f 44 24 0a")
SCORE_VALIDITY = ("read the first eligibility byte as the decoded R mask",
                  "0f b6 57 48", "0f b6 57 40")
NEXT_DESCRIPTOR = ("advance seven descriptors across the batch back edge",
                   "48 81 c3 40 01 00 00", "48 81 c3 18 01 00 00")
CASES = (
    SCORE_VALIDITY,
    HASH_LENGTH,
    RETURN_SLOT,
    TRANSPOSE,
    ("read past the last tail row", "48 0f 42 f0", "48 0f 46 f0"),
    NEXT_DESCRIPTOR,
    ("change the output index", "48 8b 43 20", "48 8b 43 18"),
    ("shift the stack frame", "48 81 ec c0 03 00 00", "48 81 ec d0 03 00 00"),
    ("hash the key twice", "49 8d b7 00 01 00 00", "49 8d b7 00 00 00 00"),
)


def redirected(elf):
    name = ENTRIES["Zip"]
    pc, size = symbol_extent(elf, name)
    code = symbol_bytes(elf, pc, size)
    # The direct call after the final prepare argument must resolve to the
    # preparation entry. Redirect it to a different linked callee.
    prefix = bytes.fromhex("48 8d 8c 24 00 03 00 00 e8")
    if code.count(prefix) != 1:
        raise ValueError("ambiguous preparation call site")
    pos = code.index(prefix) + len(prefix)
    next_pc = pc + pos + 4
    old = code[pos:pos+4]
    if next_pc + int.from_bytes(old, "little", signed=True) != symbol_extent(elf, "ed25519_simd_prepare_chunk")[0]:
        raise ValueError("unexpected original preparation target")
    new = (symbol_extent(elf, "ed25519_simd_sha512_challenge")[0] - next_pc).to_bytes(4, "little", signed=True)
    return "call SHA before preparation", (prefix + old).hex(), (prefix + new).hex()


def check(elf, audit, work):
    manifest = json.loads((audit / "manifest.json").read_text())
    if sha256(elf) != manifest["elf"]["sha256"]:
        raise ValueError("audit belongs to a different ELF")
    for path in audit.iterdir():
        if path.is_dir() and path.name not in (NS, "sources"):
            (work / path.name).symlink_to(path)
    dest = work / NS
    shutil.copytree(audit / NS, dest)
    for label, description, old, new in (
        ("Point", "accept the order-two y coordinate", "48 83 3f ec", "48 83 3f ed"),
        ("Point", "change an order-eight limb", "45 c3 f4 89 f2 ef 98 f0", "44 c3 f4 89 f2 ef 98 f0"),
        ("Strict", "check the key twice", "49 8b 7a 08", "49 8b 7a 00"),
        ("Strict", "overwrite the message pointer on rejection", "49 89 42 08", "49 89 42 10"),
    ):
        damaged = work / "mutated.elf"
        entry = {label: ENTRIES[label]}
        mutate(elf, damaged, ENTRIES[label], old, new)
        for image, reject in ((damaged, True), (elf, False)):
            _, modules = symbol_inputs(image, dest, entry)
            for module in modules:
                compile_module(work, FLAGS, NS, module)
            compile_module(work, FLAGS, NS, "AdmissionImage", reject=reject)
            if label == "Point":
                compile_module(work, FLAGS, NS, "PointClassifier", reject=reject,
                               diagnostic="Cannot find witness")
        print(f"Admission image rejected mutation: {description}", flush=True)
    for module in ("ScatterAccess", "UnwindAccess"):
        compile_module(work, FLAGS, NS, module)
    for module in ("CallerFixture", "LeafEntries", "RejectedBatch", "CoreReject", "StrictEntry", "TwoChunks", "DecoderY", "TableIdentityBytes", "HashHandoff", "CandidateReads", "ScorerMasks", "ScatterReads", "HashReads", "ExitReads", "ScalarReads", "StageReads", "EncodingReads", "RootReads", "ScreenedInputs", "UnwindReads"):
        shutil.copyfile(Path(__file__).with_name("tests") / f"{module}.v", dest / f"{module}.v")
        compile_module(work, FLAGS, NS, module)
    print("The ZIP-215 entry returned a confined rejection on the core for the padded single-row control", flush=True)
    print("The ZIP-215 entry preserved the first eight permuted outputs while the ninth row was published", flush=True)
    print("The decoder preserved the sign mask and noncanonical Y in all eight scratch lanes", flush=True)
    print("All eight table identities matched and the changed 2Z store was detected", flush=True)
    print("The 15 instructions after SHA passed the physical validity byte and digest pointer to the scorer", flush=True)
    print("The candidate loaded the three input pointers and stopped when any slot lacked its last byte", flush=True)
    print("The scorer consumed the physical RAX lane mask returned by the point check", flush=True)
    print("Scatter read only its metadata and return slot across successful and malformed inputs", flush=True)
    print("Full and padded windows reached preparation and stopped on a denied descriptor, stack copy or table-pointer byte", flush=True)
    for description, old, new in (*CASES, redirected(elf)):
        damaged = work / "mutated.elf"
        mutate(elf, damaged, ENTRIES["Zip"], old, new)
        _, modules = symbol_inputs(damaged, dest, {"Zip": ENTRIES["Zip"]})
        for module in modules:
            compile_module(work, FLAGS, NS, module)
        compile_module(work, FLAGS, NS, "Object", reject=True)
        control = {RETURN_SLOT[0]: "ReturnSlot", TRANSPOSE[0]: "Transpose",
                   HASH_LENGTH[0]: "HashPointerLength", SCORE_VALIDITY[0]: "ScoreValidity",
                   NEXT_DESCRIPTOR[0]: "NextDescriptor"}.get(description)
        if control:
            filename = control + ".v"
            shutil.copyfile(Path(__file__).with_name("tests") / filename, dest / filename)
            compile_module(work, FLAGS, NS, control)
        print(f"Batch theorem rejected mutation: {description}", flush=True)

    # Restore the linked bytes and reverse the public mathematical verdict.
    # This checks that a successful byte comparison alone cannot pass the audit.
    _, modules = symbol_inputs(elf, dest, {"Zip": ENTRIES["Zip"]})
    for module in modules:
        compile_module(work, FLAGS, NS, module)
    contract = dest / "EntryContract.v"
    source = contract.read_text()
    exact = "v=true <-> Simd0376.accepts"
    if source.count(exact) != 1:
        raise ValueError("missing verdict specification")
    # Build the genuine root first. The same command must then fail on the
    # reversed Boolean verdict, even if an intermediate theorem detects it.
    sources = sorted(str(path.relative_to(work)) for path in dest.glob("*.v"))
    subprocess.run(["coq_makefile", *FLAGS, *sources, "-o", "Makefile"], cwd=work, check=True)
    root = ["make", "-s", f"{NS}/Production.vo"]
    subprocess.run(root, cwd=work, check=True)
    contract.write_text(source.replace(exact, "v=false <-> Simd0376.accepts"))
    failed = subprocess.run(root, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    # Require a failure where the root publishes a verdict for an original row.
    line, = (i for i, text in enumerate((dest / "Production.v").read_text().splitlines(), 1)
             if "exact Verdict." in text)
    expected = (f'File "./{NS}/Production.v", line {line},', 'The term "Verdict" has type',
                "v = true <->", "while it is expected to have type", "v = false <->")
    if not failed.returncode or any(fragment not in failed.stdout for fragment in expected):
        raise AssertionError(f"expected the inverted verdict to contradict the root: {failed.stdout[-1800:]}")
    print("Batch theorem rejected an inverted acceptance specification", flush=True)

    # Damage the linked identity table and show that the public contract is
    # false for the inner kernel, preventing the production proof from building.
    damaged = work / "mutated.elf"
    shutil.copyfile(elf, damaged)
    identity = next(s for s in manifest["symbols"] if s["name"] == "IDENTITY_TABLE")
    with damaged.open("r+b") as f:
        f.seek(load_offset(f, identity["address"], identity["size"], readonly_data=True))
        if f.read(1) != b"\x01":
            raise ValueError("unexpected first limb in the valid identity table")
        f.seek(-1, 1)
        f.write(b"\x00")
    table_inputs(damaged, dest)
    contract.write_text(source)
    # Rebuild the local transitive dependencies of the public specification.
    # The imported component certificates come from the unchanged ELF audit.
    subprocess.run(["make", "-s", f"{NS}/Audit.vo"], cwd=work, check=True)
    (dest / "DamagedTable.v").write_text(
        "From Ed25519Simd.VerifyBatch Require Import Audit Tables.\n"
        "Goal forall mode pc text, ~ batch_contract mode pc text.\n"
        "Proof. intros mode pc text H. "
        "destruct (static_tables _ _ _ H) as [_ [_ Check]]. vm_compute in Check; discriminate. Qed.\n")
    compile_module(work, FLAGS, NS, "DamagedTable")
    rejected = subprocess.run(root, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not rejected.returncode or f'File "./{NS}/TableCertificate.v"' not in rejected.stdout or "Unable to unify" not in rejected.stdout:
        raise AssertionError(f"expected the root build to reject the damaged table: {rejected.stdout[-1800:]}")
    print("The production proof rejected a corrupted linked identity-table limb", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--audit", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        check(args.elf.resolve(), args.audit.resolve(), Path(temp))
