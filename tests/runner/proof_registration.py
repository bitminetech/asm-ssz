"""
Read and check the `equal` registration in lean/verification-scope.json
(ARCHITECTURE.md section 8, Registration).

The registration is the one source of each claim: for every function and ISA
with an entry, the theorem, the expected statement (contract, step bound and
machine), the public trace and non-vacuity theorems, the modules that hold
them, and, per ISA, the targets, the machine, the external callees and the
assumptions with who establishes each. A function and ISA without an entry has
no claim and is never ticked.
"""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCOPE = ROOT / "lean/verification-scope.json"
ISAS = ("x86_64", "arm64", "riscv64")
NAMESPACE = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}
LABEL = {"x86_64": "x86-64", "arm64": "ARM64", "riscv64": "RISC-V"}
TARGETS = {
    "x86_64": ["linux-x86_64", "windows-x86_64", "macos-x86_64"],
    "arm64": ["linux-arm64", "windows-arm64", "macos-arm64"],
    "riscv64": ["linux-riscv64"],
}
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
ENTRY_KEYS = {"theorem", "step_bound", "machine", "public_trace", "modules", "facts", "non_vacuity"}


def load(root=ROOT):
    return json.loads((root / "lean/verification-scope.json").read_text())["equal"]


def functions(reg):
    """Function names in registration order."""
    return list(reg["functions"])


def entry(reg, function, isa):
    """The registered entry of one function and ISA, or None."""
    return reg["functions"][function].get(isa)


def entries(reg, isa):
    """[(function, entry)] of one ISA."""
    return [(f, e) for f, e in ((f, entry(reg, f, isa)) for f in functions(reg)) if e]


def statement(reg, function, isa):
    """The expected `equal` statement, as Lean source."""
    e = entry(reg, function, isa)
    contract = reg["functions"][function]["contract"]
    return f"{contract}.spec.Equal .{isa} {e['step_bound']} ({e['machine']})"


def problems(reg, documented=None):
    """Every reason the registration is not well formed. `documented` maps a
    documented function name to the set of its requirement headings. Each message
    starts with its scope: `global:`, `<isa>:`, `<function>:` or
    `<function> on <isa>:`."""
    found = []
    if reg.get("allowed_axioms") != ALLOWED_AXIOMS:
        found.append("global: allowed_axioms must be exactly " + ", ".join(ALLOWED_AXIOMS))
    if set(reg["isas"]) != set(ISAS):
        found.append("global: isas must be exactly " + ", ".join(ISAS))
    for isa, info in reg["isas"].items():
        if info.get("targets") != TARGETS.get(isa):
            found.append(f"{isa}: targets must be {TARGETS.get(isa)}")
        if not info.get("assumptions"):
            found.append(f"{isa}: no assumptions")
        for a in info.get("assumptions", []):
            if not a.get("assumption") or not a.get("established_by"):
                found.append(f"{isa}: every assumption needs who establishes it")
        for callee, c in info.get("external_callees", {}).items():
            if not c.get("theorems") or not c.get("modules"):
                found.append(f"{isa}: external callee {callee} needs theorems and modules")
    for function, f in reg["functions"].items():
        if not re.fullmatch(r"ssz_[a-z_]+", function):
            found.append(f"{function}: not a library function name")
        if not re.fullmatch(r"Ssz\.Contract\.[A-Za-z]+", f.get("contract", "")):
            found.append(f"{function}: contract must be Ssz.Contract.<Name>")
        if documented is not None:
            if function not in documented:
                found.append(f"{function}: no document in docs/reference")
            elif any(isa in f for isa in ISAS):
                missing = {"Caller must", "Function does", "Function never"} - documented[function]
                if missing:
                    found.append(f"{function}: its document lacks " + ", ".join(sorted(missing)))
        for isa in ISAS:
            e = f.get(isa)
            if e is None:
                continue
            where = f"{function} on {isa}"
            extra = set(e) - ENTRY_KEYS
            if extra:
                found.append(f"{where}: unknown keys {sorted(extra)}")
            if e.get("theorem") != f"Ssz.{NAMESPACE[isa]}.{function}.equal":
                found.append(f"{where}: theorem must be Ssz.{NAMESPACE[isa]}.{function}.equal")
            for key in ("step_bound", "public_trace", "non_vacuity"):
                if key in e and not NAME.fullmatch(e[key]):
                    found.append(f"{where}: {key} must be one Lean name")
            for key in ("step_bound", "machine", "public_trace", "modules"):
                if not e.get(key):
                    found.append(f"{where}: no {key}")
            text = " ".join([e.get("machine", "")] + e.get("facts", []))
            if any(word in text for word in ("sorry", "<", "TODO")):
                found.append(f"{where}: the expected statement is a placeholder")
            for module in e.get("modules", []):
                if not re.fullmatch(rf"SszProofs\.{NAMESPACE[isa]}\.[A-Za-z0-9_.]+", module):
                    found.append(f"{where}: module {module} is not an SszProofs.{NAMESPACE[isa]} module")
                elif not (ROOT / "lean/Proofs" / (module.replace(".", "/") + ".lean")).exists():
                    found.append(f"{where}: module {module} has no source file")
    return found


def documented_functions(root=ROOT):
    """{function: {requirement headings}} from docs/reference/*.md."""
    found = {}
    for path in sorted((root / "docs/reference").glob("*.md")):
        current = None
        for line in path.read_text().splitlines():
            m = re.match(r"## Function `([^`]+)`", line)
            if m:
                current = found.setdefault(m.group(1), set())
            elif line.startswith("## "):
                current = None
            elif current is not None and line.startswith("### "):
                current.add(line[4:].strip())
    return found
