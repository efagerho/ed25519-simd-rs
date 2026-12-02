"""Retain the exact inputs, proof-check result, and tool versions for a release audit."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from elf import symbol_bytes, symbol_extent
from proof_build import COMPONENTS, write_project, write_symbol_bytes

HERE = Path(__file__).resolve().parent


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def tool_versions():
    commands = {"coqc": ["coqc", "--version"], "coqchk": ["coqchk", "-v"],
                "llvm-mc": [os.getenv("LLVM_MC", "llvm-mc"), "--version"],
                **{name: [name, "--version"] for name in ("nm", "objcopy", "objdump")}}
    versions = {name: {"command": command,
                       "version": subprocess.check_output(command, text=True).strip()}
                for name, command in commands.items()}
    versions["python"] = {"command": [sys.executable], "version": sys.version}
    return versions


def symbol_inputs(elf, dest, entries):
    symbols = []
    modules = []
    for label, name in entries.items():
        address, size = symbol_extent(elf, name)
        raw = symbol_bytes(elf, address, size)
        module = label + "Bytes"
        path = dest / (module + ".v")
        write_symbol_bytes(path, raw)
        with path.open("a") as f:
            f.write(f"Definition address : Z := {address}.\n")
        symbols.append((name, address, raw))
        modules.append(module)
    return symbols, modules


def proof_roots():
    roots = {ns: HERE / "crate" / name / "coq" for name, ns in COMPONENTS.items()}
    return {**roots, "PostHash": HERE / "crate/post_hash", "sha512": HERE / "sha512"}


def load_callees(elf, work, dependencies, components_to_load, overrides, *, readonly_literals=None, sources_only=False):
    """Load callee evidence for this ELF, checking named read-only data at its certified extent."""
    readonly_literals = readonly_literals or {}
    dep_symbols = {}
    digest = sha256(elf)
    roots = proof_roots()
    for name, namespaces in components_to_load.items():
        parent = overrides.get(name, dependencies)
        audit = parent / (name.replace("_", "-") + "-audit")
        if not audit.exists():
            subprocess.run([sys.executable, "-B", str(HERE / "crate" / name / "audit.py"),
                            str(elf), "--output", str(audit)], check=True)
        manifest = json.loads((audit / "manifest.json").read_text())
        if manifest["elf"]["sha256"] != digest:
            raise ValueError(f"{audit} was built against a different ELF")
        for symbol in manifest["symbols"]:
            entry = symbol["name"]
            if entry in readonly_literals:
                # The callee certificate checks all RIP-relative operands and literal bytes.
                pc = symbol["address"]
                raw = symbol_bytes(elf, pc, readonly_literals[entry], readonly_data=True)
            else:
                pc, size = symbol_extent(elf, entry)
                raw = symbol_bytes(elf, pc, size)
            if (pc != symbol["address"] or raw != (audit / symbol["path"]).read_bytes()):
                raise ValueError(f"callee evidence differs from ELF for {entry}")
            dep_symbols[entry] = (entry, pc, raw)
        for ns in namespaces:
            if sources_only:
                (work / ns).mkdir()
            for source in (audit / ns).glob("*.v"):
                checked_in = roots[ns] / source.name
                if sha256(source) != manifest["files"][f"{ns}/{source.name}"]:
                    raise ValueError(f"corrupt callee proof source {source}")
                if checked_in.exists() and source.read_bytes() != checked_in.read_bytes():
                    raise ValueError(f"callee evidence predates the current {checked_in}")
                if sources_only and source.name != "Checked.v":
                    shutil.copyfile(source, work / ns / source.name)
            if not sources_only:
                shutil.copytree(audit / ns, work / ns, ignore=shutil.ignore_patterns("Checked.*"))
    return list(dep_symbols.values())


def write_evidence(binary, work, component, checks, symbols, sources, flags, cases=None):
    """Retain one checked declaration and all of its linked symbol inputs."""
    coq_sources = sorted(work.rglob("*.v"))
    dest = work / "sources"
    dest.mkdir()
    for path in sources:
        shutil.copyfile(path, dest / path.name)
    for path in [HERE / "proof_build.py", HERE / "elf.py", Path(__file__)]:
        shutil.copyfile(path, dest / path.name)
    if component in ("verify_batch", "prepare_chunk", "key_table", "torsion", "decompress_r", "zip215"):
        shutil.copyfile(HERE / "mask_listing.py", dest / "mask_listing.py")
    dependencies = {component} if component in ("stage_round", "signature_scalar", "sha512_challenge") else {"pow2", component}
    if component == "key_table":
        dependencies.update(("cached_add", "decompress_r"))
    if component in ("zip215", "prepare_chunk", "verify_batch"):
        dependencies.add("post_hash")
        dependencies.update(("radix16", "scalar", "full_ladder", "ladder_step", "stage_round",
                             "double4", "cached_add", "decompress_r",
                             "torsion"))
    if component in ("prepare_chunk", "verify_batch"):
        dependencies.update(("signature_scalar", "key_table", "zip215"))
    if component == "verify_batch":
        dependencies.update(("prepare_chunk", "sha512_challenge"))
    if component == "full_ladder":
        dependencies.update(("ladder_step", "stage_round"))
    if component == "deferred_point":
        dependencies.update(("ladder_step", "full_ladder", "stage_round"))
    if component in ("ladder_step", "full_ladder", "deferred_point"):
        dependencies.update(("double4", "cached_add"))
    if component == "radix16":
        dependencies.add("scalar")
    for name in sorted(dependencies):
        directory = dest if component == "pow2" else dest / name
        directory.mkdir(exist_ok=True)
        for path in (HERE / "crate" / name).glob("*.py"):
            shutil.copyfile(path, directory / path.name)

    write_project(work, flags, coq_sources)
    retained = [*coq_sources, *(p for p in dest.rglob("*") if p.is_file()),
                *work.rglob("_CoqProject"), *work.rglob("*.expanded.S"),
                work / "assumptions.txt", work / "coqchk.log"]
    metadata = []
    for index, (name, address, raw) in enumerate(symbols):
        path = work / ("symbol.bin" if index == 0 else name + ".bin")
        path.write_bytes(raw)
        retained.append(path)
        metadata.append({"name": name, "address": address, "size": len(raw),
                         "path": path.name, "sha256": sha256(path)})
    if cases:
        retained.append(work / cases["path"])
    manifest = {
        "schema_version": 1, "theorem": checks["theorem"],
        "elf": {"name": binary.name, "sha256": sha256(binary)},
        "symbol": metadata[0], "symbols": metadata,
        "proof_checks": checks, "tools": tool_versions(), "cases": cases,
        "files": {str(p.relative_to(work)): sha256(p) for p in sorted(retained)},
    }
    (work / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
