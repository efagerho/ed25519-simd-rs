"""Ask Intel XED for decoded operand information, including read/write actions."""
import json
from pathlib import Path
import subprocess

from case_data import GPRS, OPS


def expected(instruction, length):
    op, dst, *src = instruction
    operands = [{"action": "RW" if op.startswith("vpmadd52") else "W", "reg": f"ZMM{dst}"}]
    if OPS[op][1].endswith("bd"):
        if op.endswith("_mem"):
            operands.append({"action": "R", "reg": f"ZMM{src[0]}"})
        base, disp = src[-2:]
        operands.append({"action": "R", "base": GPRS[base].upper(), "index": "INVALID",
                         "disp": disp, "size": 64, "address_width": 64})
    else:
        for kind, value in zip(OPS[op][1][1:], src):
            operand = {"reg": f"ZMM{value}"} if kind == "r" else {"imm": value}
            operands.append({"action": "R", **operand})
    return {"op": (op[:-4] if op.endswith("_mem") else op).upper(), "length": length, "width": 512, "mask": 0,
            "zeroing": 0, "broadcast": 0, "evex_b": 0, "encoding": 2,
            "segment_override": 0, "operands": operands}


def decode(kit, work, encodings, *, explicit=False):
    kit = Path(kit)
    driver = work / "xed-decode"
    subprocess.run(["cc", "-O2", "-I", kit / "include", Path(__file__).with_name("decode.c"),
                    kit / "lib/libxed.a", "-o", driver], check=True)
    data = "\n".join(b.hex() for b in encodings) + "\n"
    rows = subprocess.check_output([driver, *(["--explicit"] if explicit else [])], input=data, text=True).splitlines()
    if len(rows) != len(encodings):
        raise ValueError("incomplete Intel XED output")
    return list(map(json.loads, rows))


def check_core(model, kit, work):
    """Check core encodings and their decoded operands independently with XED."""
    cases = [
        ("MOVrr W32 R11 RAX", "MOV", ["R11D", "EAX"], {}),
        ("MOVrm W64 R10 (Mem RBX (Some (RCX,S4)) (Disp8 (-8)))", "MOV", ["R10"],
         {"mem": ["RBX", "RCX", 4, -8, 8]}),
        ("DEC W32 RCX", "DEC", ["ECX"], {}),
        ("TESTrr W64 R14 R14", "TEST", ["R14", "R14"], {}),
        ("CMOV CondB W64 R10 R15", "CMOVB", ["R10", "R15"], {}),
        ("SETCC CondNE RAX", "SETNZ", ["AL"], {}),
        ("PUSH R12", "PUSH", ["R12"], {}),
        ("POP R12", "POP", ["R12"], {}),
        ("CALL (-260)", "CALL_NEAR", [], {"rel": -260}),
        ("RET", "RET_NEAR", [], {}),
        ("JMP true (-10)", "JMP", [], {"rel": -10}),
        ("JCC CondNE true (-9)", "JNZ", [], {"rel": -9}),
        ("JCC CondAE false 513", "JNB", [], {"rel": 513}),
        ("KMOVWrk R11 3", "KMOVW", ["R11D", "K3"], {}),
        ("KMOVWkr 5 R14", "KMOVW", ["K5", "R14D"], {}),
        ("KORTESTW 3 6", "KORTESTW", ["K3", "K6"], {}),
        ("SHIFTcl true W64 RAX", "SHL", ["RAX"], {}),
        ("SHL1 W64 RAX", "SHL", ["RAX"], {"imm": 1}),
        ("BTSri W64 RAX 63", "BTS", ["RAX"], {"imm": 63}),
        ("KMOVQkr 1 RAX", "KMOVQ", ["K1", "RAX"], {}),
        ("KBIN KANDN 1 2 1", "KANDNW", ["K1", "K2", "K1"], {}),
        ("VMOVDQU8 8 2 true (VMem (Mem R10 (Some (R8,S1)) NoDisp))", "VMOVDQU8", ["ZMM8", "K2"],
         {"mem": ["R10", "R8", 1, 0, 64]}),
        ("VMOVDQU8 8 1 false (VReg 24)", "VMOVDQU8", ["ZMM8", "K1", "ZMM24"], {}),
        ("ALUrm8 Xor RAX (Mem R13 None (Disp8 1))", "XOR", ["AL"], {"mem": ["R13", "INVALID", 0, 1, 1]}),
        ("NOT8 RAX", "NOT", ["AL"], {}),
        ("TESTrr8 RAX RAX", "TEST", ["AL", "AL"], {}),
        ("CMPal 255", "CMP", [], {"imm": 255}),
        ("CMPmi8 (Mem RSP (Some (R13,S1)) NoDisp) 255", "CMP", [],
         {"mem": ["RSP", "R13", 1, 0, 1], "imm": 255}),
        ("MOVmr16 (Mem RSP (Some (R13,S1)) NoDisp) RAX", "MOV", ["AX"], {"mem": ["RSP", "R13", 1, 0, 2]}),
        ("VMOVDQUx 1 (Mem RCX None (Disp8 64))", "VMOVDQU", ["XMM1"], {"mem": ["RCX", "INVALID", 0, 64, 16]}),
        ("VMOVDQUx_store (Mem RBX (Some (R8,S1)) (Disp32 4096)) 1", "VMOVDQU", ["XMM1"],
         {"mem": ["RBX", "R8", 1, 4096, 16]}),
        ("KNOTW 7 2", "KNOTW", ["K7", "K2"], {}),
        ("KBIN KOR 3 2 7", "KORW", ["K3", "K2", "K7"], {}),
        ("VPCMPUQ 5 2 20 (VReg 11) 1", "VPCMPUQ", ["K5", "K2", "ZMM20", "ZMM11"], {"imm": 1}),
    ]
    cases.extend([
        ("VBIN VPADDQ 19 0 false 8 (VReg 9)", "VPADDQ", ["ZMM19", "K0", "ZMM8", "ZMM9"], {}),
        ("VBIN VPADDQ 19 1 true 8 (VReg 9)", "VPADDQ", ["ZMM19", "K1", "ZMM8", "ZMM9"], {}),
    ])
    reserved = [
        "VBIN VPADDQ 19 0 true 8 (VReg 9)",
        "VMOV false 9 0 true (VMem (Mem RSI None NoDisp))",
        "VMOVDQU8 9 0 true (VMem (Mem RSI None NoDisp))",
    ]
    encodings = model.core_encodings([instruction for instruction, *_ in cases], reserved)
    decoded = decode(kit, work, encodings, explicit=True)
    for (instruction, op, regs, fields), data, actual in zip(cases, encodings, decoded):
        expected = {"op": op, "length": len(data), "regs": regs, **fields}
        if actual != expected:
            raise ValueError(f"core XED mismatch for {instruction} ({data.hex()}): expected {expected}, got {actual}")
    for instruction, actual in zip(reserved, decoded[len(cases):], strict=True):
        if actual != {"error": "BAD_EVEX_Z_NO_MASKING"}:
            raise ValueError(f"core XED mismatch for reserved {instruction}: {actual}")
    return len(encodings)
