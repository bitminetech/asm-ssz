#!/usr/bin/env python3
"""
Show that the proof checks reject what they must.

Usage: python3 -I tests/runner/test_proof_checks.py [--lean ISA]

Always: the source scan rejects sorry, admit, native_decide, decide +native,
bv_decide, axiom declarations and debug.skipKernelTC, and ignores them in
comments and strings; the registration check rejects a placeholder statement.

With --lean ISA, after `check_proofs.sh check ISA`: deliberately wrong copies
of the first registered entry's generated files, written only under
build/verification/negative/, must fail to elaborate: one adds an assumption to
the expected statement, one changes the machine, and one adds an axiom to the audit.
"""
import copy
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_lean_sources as scan  # noqa: E402
import proof_registration as reg_mod  # noqa: E402

ROOT = reg_mod.ROOT


def rules_of(source):
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(source)
    try:
        return sorted({x["rule"] for x in scan.findings(Path(f.name))})
    finally:
        Path(f.name).unlink()


def check_scan():
    cases = [
        ("theorem t : True := by sorry\n", ["sorry"]),
        ("theorem t : True := by\n  admit\n", ["admit"]),
        ("example : 1 = 1 := by native_decide\n", ["native_decide"]),
        ("example : 1 = 1 := by decide +native\n", ["decide +native"]),
        ("example (x : BitVec 8) : x = x := by bv_decide\n", ["bv_decide"]),
        ("axiom bad : False\n", ["axiom declaration"]),
        ("private axiom bad : False\n", ["axiom declaration"]),
        ("set_option debug.skipKernelTC true\n", ["debug.skipKernelTC"]),
        ("-- sorry, admit, native_decide\n/- axiom x : False\n /- sorry -/ -/\ntheorem t : True := trivial\n", []),
        ('def s := "sorry admit"\n', []),
        ("theorem sorry_free : True := trivial\ntheorem h' : True := trivial\n", []),
        ("example : 1 = 1 := by decide +kernel\n", []),
    ]
    for source, expected in cases:
        got = rules_of(source)
        if got != expected:
            raise SystemExit(f"source scan: {source!r} gave {got}, expected {expected}")
    print(f"source scan: {len(cases)} cases correct")


def check_registration():
    reg = reg_mod.load()
    if reg_mod.problems(reg, reg_mod.documented_functions()):
        raise SystemExit("the registration has problems: " + "; ".join(reg_mod.problems(reg)))
    function, isa = next((f, i) for i in reg_mod.ISAS for f, _ in reg_mod.entries(reg, i))
    bad = copy.deepcopy(reg)
    bad["functions"][function][isa]["machine"] = "Ssz.Contract.<Function>.machine"
    bad["functions"][function][isa]["theorem"] = "Ssz.Other.equal"
    found = reg_mod.problems(bad)
    if len([p for p in found if p.startswith(f"{function} on {isa}:")]) != 2:
        raise SystemExit("the registration check missed a placeholder or a wrong theorem name")
    print("registration: placeholder and wrong theorem name rejected")


def check_lean(isa):
    import check_proofs
    reg = reg_mod.load()
    function = reg_mod.entries(reg, isa)[0][0]
    ns = reg_mod.NAMESPACE[isa]
    folder = ROOT / f"tests/runner/lean/Registered/{ns}/{function}"
    statement = (folder / "Statement.lean").read_text()
    axioms = (folder / "Axioms.lean").read_text()
    e = reg_mod.entry(reg, function, isa)
    cases = {
        # A theorem with one more hypothesis than the registered statement.
        "AddedAssumption": (statement.replace(f"  {e['theorem']}\n", f"  (fun (_ : False) => {e['theorem']})\n", 1),
                            "type mismatch"),
        "OtherMachine": (statement.replace(f"abbrev machine : Ssz.Contract.Machine",
                                           "abbrev machine0 : Ssz.Contract.Machine", 1)
                         .replace("\n\n/-- `equal`", f"\n\nabbrev machine := {{ machine0 with returned := fun _ _ => False }}\n\n/-- `equal`", 1),
                         "type mismatch"),
        "ExtraAxiom": (axioms.replace("open Lean Elab Command in",
                                      "axiom forbiddenFixture : True\ntheorem badFixture : True := forbiddenFixture\n\n"
                                      "open Lean Elab Command in", 1)
                       .replace("let names := #[", "let names := #[``badFixture,", 1),
                       "forbidden axioms"),
    }
    out = ROOT / "build/verification/negative"
    out.mkdir(parents=True, exist_ok=True)
    env = check_proofs.merged_lean_path()
    for name, (text, expected) in cases.items():
        if text in (statement, axioms):
            raise SystemExit(f"{name}: the fixture did not change the generated file")
        path = out / f"{name}.lean"
        path.write_text(text)
        r = subprocess.run(["lean", str(path)], cwd=ROOT, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / f"{name}.log").write_text(r.stdout)
        if r.returncode == 0 or expected not in r.stdout.lower():
            raise SystemExit(f"{name}: the check did not reject it\n{r.stdout[-3000:]}")
        print(f"{isa} {function} {name}: rejected")


if __name__ == "__main__":
    check_scan()
    check_registration()
    if sys.argv[1:2] == ["--lean"]:
        check_lean(sys.argv[2])
