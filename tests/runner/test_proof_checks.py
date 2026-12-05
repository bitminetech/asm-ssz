#!/usr/bin/env python3
"""
Show that the proof checks reject what they must.

Usage: python3 -I tests/runner/test_proof_checks.py [--lean ISA]

Always: the source scan rejects sorry, admit, native_decide, decide +native,
bv_decide, axiom declarations and debug.skipKernelTC, and ignores them in
comments and strings; the registration check rejects a placeholder statement;
with build/, the text alignment check rejects an ELF, COFF and Mach-O ssz.o whose
text alignment is 4, and a zero root table offset that is not a multiple of 8.

With --lean ISA, after `check_proofs.sh check ISA`: deliberately wrong copies
of the first registered entry's generated files, written only under
build/verification/negative/, must fail to elaborate: one adds an assumption to
the expected statement, one changes the machine, and one adds an axiom to the audit.
"""
import copy
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_lean_sources as scan  # noqa: E402
import check_reviewed_scope as reviewed_scope  # noqa: E402
import text_alignment  # noqa: E402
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


def check_reviewed_inputs():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)

        def git(*args):
            return reviewed_scope.git(*args, root=root).strip()

        def commit(message):
            git("add", "-A")
            git("-c", "user.name=SSZ fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "--quiet", "-m", message)
            return git("rev-parse", "HEAD")

        git("init", "--quiet")
        proof = root / "lean/Proofs/Statement.lean"
        requirements = root / "docs/reference/serialization.md"
        for path in (proof, requirements):
            path.parent.mkdir(parents=True)
        proof.write_text("def contract : Prop := False\n")
        requirements.write_text("# Serialize\n\n- Preserve the input.\n\n| ARM64 |  |  |  |  |\n")
        reviewed = commit("Reviewed")
        requirements.write_text(requirements.read_text().replace("| ARM64 |  |", "| ARM64 | ✅ |"))
        result = commit("Generated result")
        proof.write_text("def contract : Prop := True\n")
        changed_proof = commit("Changed proof inputs")
        proof.write_text("def contract : Prop := False\n")
        requirements.write_text(requirements.read_text().replace("Preserve", "Change"))
        changed_requirements = commit("Changed requirements")

        git("checkout", "--quiet", "--detach", reviewed)
        reviewed_scope.check(result, reviewed, root)
        for candidate in (changed_proof, changed_requirements):
            try:
                reviewed_scope.check(candidate, reviewed, root)
            except ValueError as exc:
                if "differs from the reviewed" in str(exc):
                    continue
                raise
            raise SystemExit("the statement check accepted changed reviewed inputs")
    print("reviewed inputs: generated ticks accepted, changed definitions and requirements rejected")


def with_alignment_4(data):
    """A copy of an object whose text section asks for alignment 4."""
    data = bytearray(data)
    if data[:4] == b"\x7fELF":
        shoff, = struct.unpack_from("<Q", data, 40)
        shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 58)
        names = struct.unpack_from("<Q", data, shoff + shstrndx * shentsize + 24)[0]
        for i in range(shnum):
            base = shoff + i * shentsize
            name, = struct.unpack_from("<I", data, base)
            if data[names + name:names + name + 6] == b".text\0":
                struct.pack_into("<Q", data, base + 48, 4)
    elif data[:4] == b"\xcf\xfa\xed\xfe":
        at = data.index(b"__text\0")
        struct.pack_into("<I", data, at + 52, 2)
    else:
        optional, = struct.unpack_from("<H", data, 16)
        for i in range(struct.unpack_from("<H", data, 2)[0]):
            base = 20 + optional + 40 * i
            if data[base:base + 6] == b".text\0":
                flags, = struct.unpack_from("<I", data, base + 36)
                struct.pack_into("<I", data, base + 36, (flags & ~0xf00000) | 0x300000)
    return bytes(data)


def check_alignment():
    objects = [ROOT / f"build/{target}/ssz.o" for target in ("linux-x86_64", "windows-x86_64", "macos-x86_64")]
    if not all(p.is_file() for p in objects):
        print("text alignment: no build/, skipped")
        return
    for path in objects:
        data = path.read_bytes()
        if text_alignment.check(data, 0x40, path.parent.name) < 8:
            raise SystemExit(f"text alignment: {path} was not accepted")
        for bad, offset in ((with_alignment_4(data), 0x40), (data, 0x44)):
            try:
                text_alignment.check(bad, offset, path.parent.name)
            except ValueError:
                continue
            raise SystemExit(f"text alignment: a bad copy of {path} was accepted")
    print("text alignment: ELF, COFF and Mach-O alignment 4 and an unaligned zero table rejected")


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
    check_reviewed_inputs()
    check_alignment()
    if sys.argv[1:2] == ["--lean"]:
        check_lean(sys.argv[2])
