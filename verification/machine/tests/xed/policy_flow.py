"""Check the linked SIMD-0376 control-flow graph against Intel XED and Coq."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

TESTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TESTS))
from xed.backend import decode

ENTRIES = ("ed25519_simd_verify_batch",)
CONDITIONS = {"JB": "CondB", "JNB": "CondAE", "JZ": "CondE", "JNZ": "CondNE", "JNBE": "CondA"}


def images(audit):
    manifest = json.loads((audit / "manifest.json").read_text())
    starts, windows = {}, {}
    for item in manifest["symbols"]:
        name = item["name"]
        if not name.startswith("ed25519_simd_"):
            continue
        data = (audit / item["path"]).read_bytes()
        if len(data) != item["size"] or hashlib.sha256(data).hexdigest() != item["sha256"]:
            raise ValueError(f"image differs from the proof manifest for {name}")
        start = item["address"]
        starts[name] = start
        for i in range(len(data)):
            pc = start + i
            if pc in windows:
                raise ValueError(f"overlapping symbols at {pc:#x}")
            windows[pc] = data[i:i + 15]
    return starts, windows


def successors(pc, ins):
    op = ins["op"]
    following = pc + ins["length"]
    if op == "RET_NEAR":
        return "Some RET", ()
    if op in ("CALL_NEAR", "JMP") or op in CONDITIONS:
        if "rel" not in ins:
            raise ValueError(f"indirect transfer at {pc:#x}: {op}")
        rel = ins["rel"]
        target = following + rel
        short = "true" if ins["length"] == 2 else "false"
        if op == "CALL_NEAR":
            return f"Some (CALL ({rel}))", (target, following)
        if op == "JMP":
            return f"Some (JMP {short} ({rel}))", (target,)
        return f"Some (JCC {CONDITIONS[op]} {short} ({rel}))", (target, following)
    if "rel" in ins or op.startswith(("J", "RET", "CALL", "LOOP")):
        raise ValueError(f"unsupported transfer at {pc:#x}: {op}")
    return "None", (following,)


def visit(pending, windows, decoded_windows, seen, cases, occupied):
    # Include both successors of a conditional and the return site of a call.
    # Literal pools and padding are visited only if reached by an edge.
    while pending:
        pc = pending.pop()
        if pc in seen:
            continue
        window = windows.get(pc)
        if window is None:
            raise ValueError(f"control left the certified symbols at {pc:#x}")
        decoded = decoded_windows[window]
        if "error" in decoded:
            raise ValueError(f"XED rejected bytes at {pc:#x}: {window.hex()} ({decoded['error']})")
        seen.add(pc)
        size = decoded["length"]
        for address in range(pc, pc + size):
            if address in occupied:
                raise ValueError(f"overlapping reachable instructions at {pc:#x} and {occupied[address]:#x}")
            occupied[address] = pc
        expected, next_pcs = successors(pc, decoded)
        cases.setdefault((window[:size], expected), pc)
        pending.extend(next_pcs)


def check(audit, kit, work):
    starts, windows = images(audit)
    unique = list(dict.fromkeys(windows.values()))
    decoded = dict(zip(unique, decode(kit, work, unique, explicit=True), strict=True))
    seen, cases, occupied = set(), {}, {}
    visit([starts[name] for name in ENTRIES], windows, decoded, seen, cases, occupied)
    policy_count = len(seen)
    policy_symbols = sum(pc in seen for pc in starts.values())
    visit(list(starts.values()), windows, decoded, seen, cases, occupied)
    source = work / "PolicyFlow.v"
    with source.open("w") as out:
        out.write("From Coq Require Import List ZArith.\n"
                  "From Machine.core Require Import Instr.\n"
                  "From Machine.tests Require Import ControlFlow.\n"
                  "Import ListNotations. Open Scope Z_scope.\n")
        for (raw, expected), pc in cases.items():
            values = ";".join(map(str, raw))
            out.write(f"Example at_{pc:x} : agrees [{values}] ({expected})=true.\n"
                      "Proof. vm_compute;reflexivity. Qed.\n")
    subprocess.run(["coqc", "-Q", str(audit / "machine"), "Machine", source.name], cwd=work, check=True)
    print(f"Core and XED agree on instruction boundaries and successors at {len(seen)} sites "
          f"in {len(starts)} symbols ({len(cases)} distinct encodings). "
          f"The Rust-facing SIMD-0376 entry reaches {policy_count} sites in {policy_symbols} symbols.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", required=True, type=Path)
    parser.add_argument("--xed-kit", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.audit.resolve(), args.xed_kit.resolve(), Path(tmp))
