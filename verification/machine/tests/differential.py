"""Compare single core instructions with the CPU from seeded architectural states.

For every instruction constructor except the control transfers, the generator
draws valid operands and a complete state. Coq takes one `Step.step` on the
bytes `Encode.encode` returns. The native runner enters the same bytes with the
same sixteen general registers, thirty-two ZMM registers, eight opmasks, ZF,
CF and data bytes, and the comparison covers all of them afterwards. A flag
the model reports as unknown is not compared. Cases the model refuses, such as
a misaligned aligned move with an enabled lane, are counted and not executed.
Call, return and jump instructions are covered by the block probes.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import subprocess

HERE = Path(__file__).resolve().parent
GPRS = ["RAX", "RCX", "RDX", "RBX", "RSP", "RBP", "RSI", "RDI", "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"]
CODE_AT, DATA_AT, DATA_SIZE = 0x10000000, 0x20000000, 512
REQUIRED = {"avx512f", "avx512bw", "avx512dq", "avx512ifma"}
EDGES = [0, 1, 2, 3, 0x7f, 0x80, 0xff, 0x100, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff,
         0x100000000, 2**52 - 1, 2**52, 2**63 - 1, 2**63, 2**64 - 1, 2**64 - 2]
ALU = ["Add", "Or", "And", "Sub", "Xor", "Cmp"]
CONDITIONS = ["CondB", "CondAE", "CondE", "CondNE", "CondA"]
VBIN = ["VPADDQ", "VPSUBQ", "VPMULLQ", "VPXORQ", "VPANDQ", "VPORQ", "VPMINUQ", "VPMADD52LUQ", "VPMADD52HUQ",
        "VPUNPCKLQDQ", "VPUNPCKHQDQ", "VPERMT2Q"]
VBINB = ["VPSUBB", "VPUNPCKLBW", "VPUNPCKHBW", "VPSHUFB", "VPXORD"]
KBIN = ["KAND", "KANDN", "KOR", "KXNOR", "KXOR"]


def lane_seed(seed, index):
    value = ((seed + 1) * 0x9E3779B97F4A7C15 + index * 0xC2B2AE3D27D4EB4F) % 2**64
    return (value, value % 4, value % 2**53)[seed % 3]


def byte_seed(seed, i):
    return ((seed + 7) * 131 + i * 197 + (i * i) % 251) % 256


class Draw:
    """Operand choices for one case. Memory operands record the pointers they need."""

    def __init__(self, rng):
        self.rng, self.pointers, self.rip, self.replaced = rng, {}, None, None

    def g(self, rsp=True):
        while True:
            name = self.rng.choice(GPRS)
            if rsp or name != "RSP":
                return name

    def w(self): return self.rng.choice(["W32", "W64"])
    def z(self): return self.rng.randrange(32)
    def x(self): return self.rng.randrange(16)
    def k(self): return self.rng.randrange(8)
    def b(self): return self.rng.choice(["true", "false"])
    def s8(self): return self.rng.choice([-128, -1, 0, 1, 127, self.rng.randrange(-128, 128)])
    def s32(self): return self.rng.choice([-2**31, -1, 0, 1, 2**31 - 1, self.rng.randrange(-2**31, 2**31)])
    def u8(self): return self.rng.choice([0, 1, 7, 8, 31, 32, 33, 63, 64, 65, 127, 128, 255, self.rng.randrange(256)])
    def zero(self, mask): return "false" if mask == 0 else self.b()

    def mem(self, tuple_size, aligned=False, rip=True):
        """An address inside the data page; `tuple_size` selects the compressed displacement."""
        form = "base" if aligned else self.rng.choice(["base", "base", "index"] + (["rip"] if rip else []))
        if form == "rip":
            self.rip = self.rng.randrange(64, 376)
            return "(RipRel d)"
        base = self.g()
        n = tuple_size
        disp = self.rng.choice([-64, 0, 64] if aligned else
                               [-128, -64, -n, -8, -5, -1, 0, 1, 3, 8, n, min(2 * n, 64), 64, 120, 127])
        self.pointers[base] = DATA_AT + (256 if base == "RSP" else 192)
        index = "None"
        if form == "index":
            while True:
                register = self.g(rsp=False)
                if register != base:
                    break
            self.pointers[register] = self.rng.randrange(8)
            index = f"(Some ({register}, S{self.rng.choice([1, 2, 4, 8])}))"
        return f"(Mem {base} {index} (disp_for {n} {base} ({disp})))"

    def vsrc(self, broadcast=True):
        choice = self.rng.random()
        if choice < 0.4:
            return f"(VReg {self.z()})"
        if choice < 0.7 or not broadcast:
            return f"(VMem {self.mem(64)})"
        return f"(VBcst {self.mem(8)})"


def _vbin(d):
    mask = d.k()
    return f"VBIN {d.rng.choice(VBIN)} {d.z()} {mask} {d.zero(mask)} {d.z()} {d.vsrc()}"


def _vmov(d):
    aligned, mask = d.b(), d.k()
    if d.rng.random() < 0.25:
        return f"VMOV true {d.z()} 0 false (VReg {d.z()})"
    address = d.mem(64, aligned=(aligned == "true" and d.rng.random() < 0.7))
    return f"VMOV {aligned} {d.z()} {mask} {d.zero(mask)} (VMem {address})"


def _vmovstore(d):
    aligned = d.b()
    return f"VMOVstore {aligned} {d.mem(64, aligned=(aligned == 'true' and d.rng.random() < 0.7))} {d.k()} {d.z()}"


def _vmovdqu8(d):
    mask = d.k()
    source = f"(VReg {d.z()})" if d.rng.random() < 0.4 else f"(VMem {d.mem(64)})"
    return f"VMOVDQU8 {d.z()} {mask} {d.zero(mask)} {source}"


def _gather(d):
    destination = d.z()
    while True:
        index = d.z()
        if index != destination:
            break
    d.replaced = (index, [d.rng.randrange(0, 500) for _ in range(8)])
    return f"VPGATHERQQ {destination} {d.rng.randrange(1, 8)} {index} {DATA_AT}"


def _alu_ri(d):
    encoding = d.rng.choice(["Imm8", "Imm32", "ImmAcc"])
    register = "RAX" if encoding == "ImmAcc" else d.g()
    return f"ALUri {d.rng.choice(ALU)} {d.w()} {register} ({d.s8() if encoding == 'Imm8' else d.s32()}) {encoding}"


def _alu_mi(d):
    encoding = d.rng.choice(["Imm8", "Imm32"])
    return f"ALUmi {d.rng.choice(ALU)} {d.w()} {d.mem(1)} ({d.s8() if encoding == 'Imm8' else d.s32()}) {encoding}"


def _imul(d):
    short = d.b()
    return f"IMUL3 {d.w()} {d.g()} {d.g()} ({d.s8() if short == 'true' else d.s32()}) {short}"


def _ymm_store(d):
    aligned = d.b()
    return f"VMOVDQy_store {aligned} {d.mem(1, aligned=(aligned == 'true'))} {d.x()}"


# One generator per constructor of Machine.core.Instr.instr, in declaration
# order. CALL, RET, JMP and JCC leave the instruction stream and are omitted.
FORMS = {
    "MOVrr": lambda d: f"MOVrr {d.w()} {d.g()} {d.g()}",
    "MOVrm": lambda d: f"MOVrm {d.w()} {d.g()} {d.mem(1)}",
    "MOVmr": lambda d: f"MOVmr {d.w()} {d.mem(1)} {d.g()}",
    "MOVrm8": lambda d: f"MOVrm8 {d.g()} {d.mem(1)}",
    "MOVmr8": lambda d: f"MOVmr8 {d.mem(1)} {d.g()}",
    "MOVmr16": lambda d: f"MOVmr16 {d.mem(1)} {d.g()}",
    "MOVri32": lambda d: f"MOVri32 {d.g()} {d.rng.choice([0, 1, 2**31, 2**32 - 1, d.rng.getrandbits(32)])}",
    "MOVri64": lambda d: f"MOVri64 {d.g()} {d.rng.choice(EDGES + [d.rng.getrandbits(64)])}",
    "MOVrsi": lambda d: f"MOVrsi {d.g()} ({d.s32()})",
    "MOVmsi": lambda d: f"MOVmsi {d.mem(1)} ({d.s32()})",
    "MOVZXrr8": lambda d: f"MOVZXrr8 {d.g()} {d.g()}",
    "MOVZXrm": lambda d: f"MOVZXrm {d.b()} {d.g()} {d.mem(1)}",
    "LEA": lambda d: f"LEA {d.g()} {d.mem(1)}",
    "ALUrr": lambda d: f"ALUrr {d.rng.choice(ALU)} {d.w()} {d.g()} {d.g()}",
    "ALUrr8": lambda d: f"ALUrr8 {d.rng.choice(ALU)} {d.g()} {d.g()}",
    "ALUrm": lambda d: f"ALUrm {d.rng.choice(ALU)} {d.w()} {d.g()} {d.mem(1)}",
    "ALUri": _alu_ri,
    "ALUmi": _alu_mi,
    "TESTrr": lambda d: f"TESTrr {d.w()} {d.g()} {d.g()}",
    "ALUrm8": lambda d: f"ALUrm8 {d.rng.choice(ALU)} {d.g()} {d.mem(1)}",
    "TESTrr8": lambda d: f"TESTrr8 {d.g()} {d.g()}",
    "NOT8": lambda d: f"NOT8 {d.g()}",
    "BTSri": lambda d: f"BTSri {d.w()} {d.g()} {d.u8()}",
    "CMPal": lambda d: f"CMPal {d.u8()}",
    "CMPmi8": lambda d: f"CMPmi8 {d.mem(1)} {d.u8()}",
    "TESTri": lambda d: f"TESTri {d.g()} ({d.s32()})",
    "INC": lambda d: f"INC {d.w()} {d.g()}",
    "DEC": lambda d: f"DEC {d.w()} {d.g()}",
    "NOT": lambda d: f"NOT {d.w()} {d.g()}",
    "SHIFT": lambda d: f"SHIFT {d.b()} {d.w()} {d.g()} {d.u8()}",
    "SHIFTcl": lambda d: f"SHIFTcl {d.b()} {d.w()} {d.g()}",
    "SHL1": lambda d: f"SHL1 {d.w()} {d.g()}",
    "SHR1": lambda d: f"SHR1 {d.w()} {d.g()}",
    "IMUL3": _imul,
    "CMOV": lambda d: f"CMOV {d.rng.choice(CONDITIONS)} {d.w()} {d.g()} {d.g()}",
    "SETCC": lambda d: f"SETCC {d.rng.choice(CONDITIONS)} {d.g()}",
    "PUSH": lambda d: f"PUSH {d.g()}",
    "POP": lambda d: f"POP {d.g()}",
    "VBIN": _vbin,
    "VPBLENDMQ": lambda d: f"VPBLENDMQ {d.z()} {d.k()} {d.z()} {d.z()}",
    "VSHIFT": lambda d: f"VSHIFT {d.b()} {d.z()} {d.z()} {d.u8()}",
    "VSHUFI64X2": lambda d: f"VSHUFI64X2 {d.z()} {d.z()} {d.z()} {d.rng.randrange(256)}",
    "VINSERTI64X4": lambda d: f"VINSERTI64X4 {d.z()} {d.z()} {d.mem(32)} {d.rng.randrange(2)}",
    "VEXTRACTI64X4": lambda d: f"VEXTRACTI64X4 {d.mem(32)} {d.z()} {d.rng.randrange(2)}",
    "VMOV": _vmov,
    "VMOVDQU8": _vmovdqu8,
    "VMOVstore": _vmovstore,
    "VPBROADCASTQr": lambda d: f"VPBROADCASTQr {d.z()} {d.g()}",
    "VPBROADCASTQm": lambda d: f"VPBROADCASTQm {d.z()} {d.mem(8)}",
    "VPCMPEQQ": lambda d: f"VPCMPEQQ {d.k()} {d.k()} {d.z()} {d.vsrc()}",
    "VPCMPUQ": lambda d: f"VPCMPUQ {d.k()} {d.k()} {d.z()} {d.vsrc()} {d.rng.randrange(8)}",
    "VPTESTMQ": lambda d: f"VPTESTMQ {d.k()} {d.z()} {d.vsrc()}",
    "VPTESTMB": lambda d: f"VPTESTMB {d.k()} {d.z()} {d.z()}",
    "VPMOVQ2M": lambda d: f"VPMOVQ2M {d.k()} {d.z()}",
    "VPMOVM2B": lambda d: f"VPMOVM2B {d.z()} {d.k()}",
    "VPABSB": lambda d: f"VPABSB {d.z()} {d.z()}",
    "VPMOVZXWQ": lambda d: f"VPMOVZXWQ {d.z()} {d.mem(16)}",
    "VPMOVZXBQ": lambda d: f"VPMOVZXBQ {d.z()} {d.mem(8)}",
    "VPGATHERQQ": _gather,
    "KMOVWrk": lambda d: f"KMOVWrk {d.g()} {d.k()}",
    "KMOVQkr": lambda d: f"KMOVQkr {d.k()} {d.g()}",
    "KMOVWkr": lambda d: f"KMOVWkr {d.k()} {d.g()}",
    "KORTESTW": lambda d: f"KORTESTW {d.k()} {d.k()}",
    "KNOTW": lambda d: f"KNOTW {d.k()} {d.k()}",
    "KBIN": lambda d: f"KBIN {d.rng.choice(KBIN)} {d.k()} {d.k()} {d.k()}",
    "VZEROUPPER": lambda d: "VZEROUPPER",
    "VMOVDQUx": lambda d: f"VMOVDQUx {d.x()} {d.mem(1)}",
    "VMOVDQUx_store": lambda d: f"VMOVDQUx_store {d.mem(1)} {d.x()}",
    "VMOVDQUy": lambda d: f"VMOVDQUy {d.x()} {d.mem(1)}",
    "VMOVDQy_store": _ymm_store,
    "VMOVQstore": lambda d: f"VMOVQstore {d.mem(1)} {d.x()}",
    "VMOVQload": lambda d: f"VMOVQload {d.x()} {d.mem(1)}",
    "VPANDNx": lambda d: f"VPANDNx {d.x()} {d.x()} {d.x()}",
    "VBINB": lambda d: f"VBINB {d.rng.choice(VBINB)} {d.z()} {d.z()} {d.z()}",
    "VPBROADCASTBr": lambda d: f"VPBROADCASTBr {d.z()} {d.g()}",
    "VPRORQ": lambda d: f"VPRORQ {d.z()} {d.z()} {d.u8()}",
    "VPTERNLOGQ": lambda d: f"VPTERNLOGQ {d.z()} {d.z()} {d.z()} {d.rng.randrange(256)}",
}
TRANSFERS = {"CALL", "RET", "JMP", "JCC"}


def generate(seed, count):
    """`count` cases per constructor. A case fixes the instruction and the whole entry state."""
    rng = random.Random(seed)
    cases = []
    for name, form in FORMS.items():
        for _ in range(count):
            draw = Draw(rng)
            term = form(draw)
            word = lambda: rng.choice(EDGES) if rng.random() < 0.5 else rng.getrandbits(64)
            gprs = [word() for _ in range(16)]
            if rng.random() < 0.3:  # equal registers give zero results and equal comparisons
                gprs[rng.randrange(16)] = gprs[rng.randrange(16)]
            if rng.random() < 0.5:  # CL around the operand widths
                gprs[1] = rng.choice([0, 1, 31, 32, 33, 63, 64, 65, 255]) | (rng.getrandbits(56) << 8) * rng.randrange(2)
            gprs[4] = DATA_AT + 256
            for register, value in draw.pointers.items():
                gprs[GPRS.index(register)] = value
            masks = [rng.choice([0, 0xff, 0xffff, 2**64 - 1, rng.getrandbits(8), rng.getrandbits(16),
                                 rng.getrandbits(64)]) for _ in range(8)]
            cases.append({"id": len(cases), "constructor": name, "instruction": term, "seed": (seed * 1000003 + len(cases)) % 2**48,
                          "gprs": gprs, "masks": masks, "zf": rng.random() < 0.5, "cf": rng.random() < 0.5,
                          "rip": draw.rip, "replaced": draw.replaced or (99, [0] * 8)})
    return cases


def initial(case):
    register, lanes = case["replaced"]
    vectors = [lanes[j] if r == register else lane_seed(case["seed"], 8 * r + j) for r in range(32) for j in range(8)]
    return (case["gprs"] + vectors + case["masks"] + [int(case["zf"]), int(case["cf"])]
            + [byte_seed(case["seed"], i) for i in range(DATA_SIZE)])


def entry_names():
    return ([name.lower() for name in GPRS] + [f"zmm{r}[{j}]" for r in range(32) for j in range(8)]
            + [f"k{i}" for i in range(8)] + ["zf", "cf"] + [f"data[{i}]" for i in range(DATA_SIZE)])


def predict(model, cases):
    """Model result per case: None when the model does not step, else (bytes, expected observation)."""
    header = ("From Coq Require Import ZArith List Bool.\n"
              "From Machine.core Require Import Bits State Instr Encode.\n"
              "From Machine Require Import tests.Differential.\n"
              "Import ListNotations. Open Scope Z_scope.\n"
              "Set Printing Width 10000000. Set Printing Depth 10000000.\n")
    numbers = lambda values: "[" + ";".join(map(str, values)) + "]"
    workers = max(1, min(len(os.sched_getaffinity(0)), 1 + len(cases) // 32))
    batches = [cases[i::workers] for i in range(workers)]

    def evaluate(index):
        lines = [header]
        for case in batches[index]:
            ins = (f"(rip_relative (fun d => {case['instruction']}) {case['rip']})" if case["rip"] is not None
                   else f"({case['instruction']})")
            register, lanes = case["replaced"]
            lines.append(f"Eval vm_compute in ({case['id']}, result {ins} {case['seed']} {numbers(case['gprs'])} "
                         f"{numbers(case['masks'])} {str(case['zf']).lower()} {str(case['cf']).lower()} "
                         f"{register}%nat {numbers(lanes)}).\n")
        source = model.work / f"Differential{index}.v"
        source.write_text("".join(lines))
        return subprocess.check_output(["coqc", *model.flags, source.name], cwd=model.work, text=True)

    with ThreadPoolExecutor(workers) as pool:
        output = "".join(pool.map(evaluate, range(workers)))
    reported = {int(m.group(1)): [int(v) for v in m.group(2).split(";")]
                for m in re.finditer(r"= \((\d+), \[([-0-9; ]+)\]\)", output)}
    if len(reported) != len(cases):
        raise ValueError("unexpected Coq output for the differential cases")
    results = {}
    for case in cases:
        row = reported[case["id"]]
        if row[0] in (-2, -3):
            raise ValueError(f"differential case {case['id']} ({case['instruction']}) is not a valid fall-through instruction")
        if row[0] == -1:
            results[case["id"]] = None
            continue
        length, changes = row[0], row[1 + row[0]:]
        expected = initial(case)
        for index, value in zip(changes[0::2], changes[1::2]):
            expected[index] = value
        results[case["id"]] = (bytes(row[1:1 + length]), expected)
    return results


def execute(work, cases, results, cpu):
    """Observation per executed case, or a fault record."""
    binary = work / "differential"
    subprocess.run(["cc", HERE / "native/differential.S", HERE / "native/differential.c", "-o", binary], check=True)
    lines = []
    for case in cases:
        if results[case["id"]] is None:
            continue
        code = results[case["id"]][0]
        register, lanes = case["replaced"]
        lines.append(" ".join(map(str, [case["id"], case["seed"], register, *lanes, *case["gprs"], *case["masks"],
                                        int(case["zf"]), int(case["cf"]), len(code), *code])))
    run = subprocess.run([binary], input="\n".join(lines) + "\n", capture_output=True, text=True, timeout=600,
                         preexec_fn=lambda: os.sched_setaffinity(0, {cpu}))
    observed = {}
    for line in run.stdout.splitlines():
        fields = line.split()
        if fields[0] == "FAULT":
            observed[int(fields[1])] = {"signal": int(fields[2])}
        else:
            observed[int(fields[0])] = list(map(int, fields[1:]))
    return run.returncode, observed


def check(model, work, seed, count, cpu):
    """Run the comparison. Returns (summary, None) or (summary, failure record)."""
    missing = REQUIRED.difference(cpu.get("flags", "").split())
    if missing:
        raise ValueError("differential comparison requires " + ", ".join(sorted(missing)))
    cases = generate(seed, count)
    results = predict(model, cases)
    status, observed = execute(work, cases, results, int(cpu["processor"]))
    names = entry_names()
    agreed, refused = Counter(), Counter()
    summary = {"seed": seed, "per_constructor": count, "constructors": len(FORMS)}
    for case in cases:
        if results[case["id"]] is None:
            refused[case["constructor"]] += 1
            continue
        code, expected = results[case["id"]]
        got = observed.get(case["id"])
        if isinstance(got, list):
            differing = [{"entry": name, "model": want, "cpu": have} for name, want, have in zip(names, expected, got)
                         if want != have and not (name in ("zf", "cf") and want == -1)]
            if not differing and len(got) == len(expected):
                agreed[case["constructor"]] += 1
                continue
            got = {"differing": differing[:16]}
        failure = {"stage": "differential execution", "differential_case": {**case, "bytes": code.hex()},
                   "expected": "agreement on every register, opmask, modeled flag and data byte",
                   "observed": got if got is not None else {"runner_exit": status}}
        return summary, failure
    untested = sorted(name for name in FORMS if not agreed[name])
    if untested:
        raise ValueError("no executed differential case for " + ", ".join(untested))
    summary.update(cases=sum(agreed.values()), refused_by_model=sum(refused.values()))
    return summary, None
