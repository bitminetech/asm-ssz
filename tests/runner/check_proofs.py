#!/usr/bin/env python3
"""
Check the registered `equal` proofs of one or more ISAs and write a
machine-readable result (ARCHITECTURE.md section 8, Proof validation).

Usage, from the repo root, with pinned Lean 4.36.0 on PATH:
  python3 -I tests/runner/check_proofs.py mathlib-modules
  python3 -I tests/runner/check_proofs.py check [--skip STEP,...] [--vectors DIR] GROUP...

GROUP is x86_64, arm64, riscv64 or reference. For each ISA it writes
build/verification/proofs-<isa>.json. For every function it records the six
checks of section 8, each true or false:

- registration: the entry is well formed, its document has the Caller must,
  Function does and Function never lists, and its generated statement files and
  `### Proofs` bullets match the registration;
- statement: Registered/<ISA>/<function>/Statement.lean elaborates, so each
  theorem has exactly the registered type;
- axioms: Registered/<ISA>/<function>/Axioms.lean passes for every theorem of
  the entry, and no Lean source in the entry's import closure fails
  check_lean_sources.py;
- kernel_replay: `leanchecker --fresh Registered.<ISA>` succeeds;
- built_code: per target, the artifact check and the image generators agree
  with build/ of this commit;
- callees: every call in build/linux-<isa>/calls.txt is to a registered function
  whose checks all pass, or to an external callee whose theorems pass the audit.

A function without an entry is recorded as not registered. The ISA steps
`audit_files` (Check<ISA>.lean) and `modules` (every module of the ISA) do not
decide a function's checks; they fail the run. `--skip` names steps to leave
out, for a local run: their result is "skipped", which never counts as passed.

For the reference group it builds every shared module, runs the reference
axiom audits and, with --vectors, the reference vectors, and writes
build/verification/proofs-reference.json.

It exits 1 when any check fails.
"""

import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_registration as reg_mod  # noqa: E402
import generate_proof_files as gen  # noqa: E402
import check_reviewed_scope as reviewed_scope  # noqa: E402

ROOT = reg_mod.ROOT
OUT = ROOT / "build/verification"
STEPS = ("statement", "axioms", "callee_audit", "kernel_replay", "built_code", "audit_files", "modules",
         "reference_vectors")
DEPENDENCY_PACKAGES = ("asm-crypto", "x86lean", "Sail")
AXIOM_LINE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
NO_AXIOM_LINE = re.compile(r"'([^']+)' does not depend on any axioms")


def log(message):
    print(f"[check_proofs {time.strftime('%H:%M:%S')}] {message}", flush=True)


def run(args, output=None, env=None):
    """Run a command; save its output to OUT/output. Returns (ok, text)."""
    log("$ " + " ".join(str(a) for a in args))
    start = time.time()
    result = subprocess.run([str(a) for a in args], cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if output:
        (OUT / output).parent.mkdir(parents=True, exist_ok=True)
        (OUT / output).write_text(result.stdout)
    log(f"  exit {result.returncode} after {time.time() - start:.0f} s")
    if result.returncode:
        print("\n".join(result.stdout.splitlines()[-40:]), flush=True)
    return result.returncode == 0, result.stdout


def python(script, *args, output=None):
    return run([sys.executable, "-I", f"tests/runner/{script}", *args], output)


# Mathlib modules for `lake exe cache get`.

def mathlib_modules():
    """Every Mathlib module that a Lean source of this repo or of a non-Mathlib
    dependency imports. The cache fetch takes these and their imports."""
    bases = [ROOT / "lean", ROOT / "tests/runner/lean"]
    bases += [ROOT / ".lake/packages" / p for p in DEPENDENCY_PACKAGES]
    found = set()
    for base in bases:
        for directory, dirs, names in os.walk(base):
            dirs[:] = [d for d in dirs if d not in (".lake", ".git")]
            for name in names:
                if not name.endswith(".lean"):
                    continue
                with open(os.path.join(directory, name), encoding="utf-8", errors="replace") as f:
                    head = f.read(16384)   # imports come first
                found.update(re.findall(r"(?m)^\s*(?:public\s+)?import\s+(Mathlib(?:\.[\w']+)*)", head))
    return sorted(found)


# Lean import closure, for the source scan of each entry.

def module_file(module):
    """The source file of a module of this repo, or None for a dependency."""
    rel = module.replace(".", "/") + ".lean"
    for base in ("lean/Reference", "lean/Models", "lean/Proofs", "lean/Imports/ethlib", "tests/runner/lean"):
        path = ROOT / base / rel
        if path.exists():
            return path
    return None


def closure(modules):
    """Source files of this repo in the import closure of the modules."""
    seen, todo = {}, list(modules)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        path = module_file(module)
        seen[module] = path
        if path:
            todo += re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.']+)", path.read_text())
    return {p for p in seen.values() if p}


# Lean steps.

def lake_build(*targets, output):
    return run(["lake", "build", *targets], output)


def axioms_passed(text, label, names):
    """Each name has an AXIOMS PASS line under the label and no line is forbidden."""
    if "FORBIDDEN AXIOMS" in text:
        return False
    passed = set(re.findall(rf"AXIOMS PASS {re.escape(label)} (\S+):", text))
    return set(names) <= passed


def print_axioms_passed(text):
    """Every `#print axioms` line names only allowed axioms; returns (ok, lines)."""
    lines, ok = [], True
    allowed = set(reg_mod.ALLOWED_AXIOMS)
    for m in AXIOM_LINE.finditer(text):
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        lines.append({"name": m.group(1), "axioms": sorted(axioms)})
        ok &= axioms <= allowed
    for m in NO_AXIOM_LINE.finditer(text):
        lines.append({"name": m.group(1), "axioms": []})
    return ok and bool(lines), lines


def merged_lean_path():
    """LEAN_PATH with a merged EthLib root first. EthLib's modules are split between
    asm-crypto's build folder and this one, and Lean takes the first root that has an
    EthLib folder, so a fresh `leanchecker` needs one root with both."""
    merged = OUT / "leanpath"
    if merged.exists():
        subprocess.run(["rm", "-rf", str(merged)], check=True)
    for build in (ROOT / ".lake/packages/asm-crypto/.lake/build/lib/lean", ROOT / ".lake/build/lib/lean"):
        for path in (build / "EthLib").rglob("*"):
            if path.is_file():
                target = merged / path.relative_to(build)
                target.parent.mkdir(parents=True, exist_ok=True)
                if target.exists():
                    raise SystemExit(f"EthLib module given twice: {path.relative_to(build)}")
                target.symlink_to(path)
    base = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    return {**os.environ, "LEAN_PATH": f"{merged}:{base}"}


def kernel_replay(module, output):
    return run(["leanchecker", "--fresh", module], output, env=merged_lean_path())


# Built code.

def built_code(isa):
    """{target: bool} from the artifact check and the image generators of one ISA."""
    targets = reg_mod.TARGETS[isa]
    zero, _ = python("generate_zero_table.py", "--check", output=f"{isa}/zero-table.log")
    if isa == "x86_64":
        image, _ = python("generate_x86_64_ssz_image.py", "--check", output="x86_64/image.log")
        ok, text = python("check_x86_64_ssz_artifacts.py", output="x86_64/artifacts.json")
        checked = {r["target"] for r in json.loads(text)} if ok else set()
    elif isa == "arm64":
        ok_render, rendered = python("check_arm64_ssz_artifacts.py", "--render", output="arm64/image.lean")
        image = ok_render and rendered == (ROOT / "lean/Models/SszModels/ARM64/Image.lean").read_text()
        ok, text = python("check_arm64_ssz_artifacts.py", output="arm64/artifacts.json")
        checked = {r["target"] for r in json.loads(text)["artifacts"]} if ok else set()
    else:
        image, _ = python("generate_riscv64_ssz_image.py", "--check", output="riscv64/image.log")
        lld = next((c for c in ("ld.lld", "ld.lld-18") if subprocess.run(
            ["sh", "-c", f"command -v {c}"], capture_output=True).returncode == 0), None)
        args = ["--lld", lld] if lld else []
        ok, text = python("check_riscv64_ssz_artifacts.py", *args, output="riscv64/artifacts.json")
        report = json.loads(text) if ok else {}
        checked = {report["target"]} if ok else set()
        if ok and not report.get("fresh_link"):
            log("  no ld.lld: the RISC-V check compared the runner and bench, without a fresh link")
    return {t: bool(zero and image and ok and t in checked) for t in targets}


# One ISA.

def check_isa(isa, skip, sources, deps_ok, reg, documented):
    ns = reg_mod.NAMESPACE[isa]
    entries = dict(reg_mod.entries(reg, isa))
    outputs = gen.outputs()
    problems = reg_mod.problems(reg, documented)
    result = {"isa": isa, "label": reg_mod.LABEL[isa], "targets": reg_mod.TARGETS[isa],
              "steps": {}, "functions": {}}
    steps = result["steps"]
    steps["dependencies"] = deps_ok
    steps["sources"] = sources["passed"]
    steps["registration_file"] = not problems
    if problems:
        steps["registration_problems"] = problems

    def skipped(step):
        if step in skip:
            steps[step] = "skipped"
            return True
        return False

    statement, axioms = {}, {}
    for function, e in entries.items():
        if not skipped("statement"):
            statement[function], _ = lake_build(f"Registered.{ns}.{function}.Statement",
                                                output=f"{isa}/{function}-statement.log")
        if not skipped("axioms"):
            ok, text = lake_build(f"Registered.{ns}.{function}.Axioms", output=f"{isa}/{function}-axioms.log")
            axioms[function] = ok and axioms_passed(text, f"{isa} {function}", gen.entry_theorems(e))
    callee_audit = False
    if not skipped("callee_audit"):
        ok, text = lake_build(f"Registered.{ns}", output=f"{isa}/callees.log")
        names = [t for c in reg["isas"][isa].get("external_callees", {}).values() for t in c["theorems"]]
        callee_audit = ok and axioms_passed(text, f"{isa} callees", names)
        steps["callee_audit"] = callee_audit
    kernel = False
    if not skipped("kernel_replay"):
        kernel, _ = kernel_replay(f"Registered.{ns}", f"{isa}/kernel.log")
        steps["kernel_replay"] = kernel
    code = {t: False for t in reg_mod.TARGETS[isa]}
    if not skipped("built_code"):
        code = built_code(isa)
        steps["built_code"] = code
    if not skipped("audit_files"):
        module = reg["isas"][isa]["audit_module"]
        ok, text = lake_build(module, output=f"{isa}/{module}.log")
        printed_ok, lines = print_axioms_passed(text)
        steps["audit_files"] = ok and printed_ok
        steps["audit_file_axioms"] = lines
    if not skipped("modules"):
        steps["modules"], _ = lake_build(f"Modules.{ns}", output=f"{isa}/modules.log")

    failing = {ROOT / f for f in sources["failures"]}
    calls = {}
    calls_path = ROOT / f"build/linux-{isa}/calls.txt"
    if calls_path.exists():
        for line in calls_path.read_text().splitlines():
            caller, callee = line.split()
            calls.setdefault(caller, set()).add(callee)
    steps["calls_file"] = calls_path.exists()

    def own_checks(function):
        e = entries[function]
        files = [ROOT / f"tests/runner/lean/Registered/{ns}/{function}/{p}.lean" for p in ("Statement", "Axioms")]
        generated = all(outputs.get(p) == (p.read_text() if p.exists() else None) for p in files)
        doc = next((p for p in outputs if p.suffix == ".md" and f"## Function `{function}`" in outputs[p]), None)
        doc_ok = doc is not None and doc.read_text() == outputs[doc]
        scopes = ("global:", f"{isa}:", f"{function}:", f"{function} on {isa}:")
        mine = [p for p in problems if p.startswith(scopes)]
        tainted = sorted(str(p.relative_to(ROOT)) for p in closure(e["modules"]) & failing)
        return {
            "registration": deps_ok and generated and doc_ok and not mine,
            "statement": bool(statement.get(function)),
            "axioms": bool(axioms.get(function)) and not tainted,
            "kernel_replay": kernel is True,
            "built_code": dict(code),
        }, tainted

    records = {}
    for function in reg_mod.functions(reg):
        if function not in entries:
            records[function] = {"registered": False, "proved": False}
            continue
        checks, tainted = own_checks(function)
        e = entries[function]
        records[function] = {"registered": True, "theorem": e["theorem"],
                             "statement": reg_mod.statement(reg, function, isa),
                             "public_trace": e["public_trace"], "non_vacuity": e.get("non_vacuity"),
                             "checks": checks}
        if tainted:
            records[function]["sources_in_closure_failing"] = tainted

    def own_ok(function):
        c = records[function]["checks"]
        return (all(c[k] is True for k in ("registration", "statement", "axioms", "kernel_replay"))
                and all(c["built_code"].get(t) for t in reg_mod.TARGETS[isa]))

    external = reg["isas"][isa].get("external_callees", {})

    def callees_ok(function, seen):
        # A call cycle (self recursion, or the joint recursion of the Merkle helpers)
        # closes here. Every function on it is registered and passed own_ok on the
        # way in (the first one in `proved`), and the induction over the cycle is in
        # their Lean proofs, which the statement, axiom and kernel checks cover.
        if function in seen:
            return True
        for callee in sorted(calls.get(function, ())):
            if callee in external:
                if not (callee_audit and all(code.values())):
                    return False
            elif callee not in records or not records[callee].get("registered"):
                return False
            elif not own_ok(callee) or not callees_ok(callee, seen | {function}):
                return False
        return calls_path.exists()

    for function, record in records.items():
        if not record["registered"]:
            continue
        record["calls"] = sorted(calls.get(function, ()))
        record["checks"]["callees"] = callees_ok(function, set())
        record["proved"] = own_ok(function) and record["checks"]["callees"]
    result["functions"] = records
    return result


def check_reference(skip, sources, deps_ok, vectors):
    result = {"group": "reference", "steps": {"dependencies": deps_ok, "sources": sources["passed"]}}
    steps = result["steps"]
    if "modules" in skip:
        steps["modules"] = "skipped"
    else:
        steps["modules"], _ = lake_build("SszReference", "Modules.Shared", output="reference/modules.log")
    if "audit_files" in skip:
        steps["audit_files"] = "skipped"
    else:
        modules = sorted(f"SszProofs.Reference.{p.stem}"
                         for p in (ROOT / "lean/Proofs/SszProofs/Reference").glob("Axioms*.lean"))
        ok, text = lake_build(*modules, output="reference/axioms.log")
        printed_ok, lines = print_axioms_passed(text)
        steps["audit_files"] = ok and printed_ok
        steps["audit_file_axioms"] = lines
    if "reference_vectors" in skip or not vectors:
        steps["reference_vectors"] = "skipped"
    else:
        steps["reference_vectors"], _ = run(["lake", "exe", "ssz-reference-vectors", vectors],
                                            "reference/vectors.log")
    return result


def main(argv):
    if argv[:1] == ["mathlib-modules"]:
        print("\n".join(mathlib_modules()))
        return 0
    if argv[:1] != ["check"]:
        sys.exit(__doc__)
    argv, skip, vectors = argv[1:], set(), None
    while argv and argv[0].startswith("--"):
        if argv[0] == "--skip":
            skip |= set(argv[1].split(","))
        elif argv[0] == "--vectors":
            vectors = argv[1]
        else:
            sys.exit("unknown option " + argv[0])
        argv = argv[2:]
    groups = argv or list(reg_mod.ISAS) + ["reference"]
    if not set(groups) <= set(reg_mod.ISAS) | {"reference"} or not skip <= set(STEPS):
        sys.exit(__doc__)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.36.0,"):
        sys.exit("expected pinned Lean 4.36.0, found: " + version)
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    reviewed = os.environ.get("SSZ_EXPECTED_COMMIT")
    candidate = os.environ.get("GITHUB_SHA", "") if reviewed else head
    checked_paths = (*reviewed_scope.FIXED, "docs/reference", "docs/verification.md")
    dirty = bool(reviewed_scope.git("status", "--porcelain", "--", *checked_paths, root=ROOT).strip())
    if os.environ.get("GITHUB_ACTIONS") == "true" and not reviewed:
        sys.exit("CI requires SSZ_EXPECTED_COMMIT for the registered proof checks")
    if reviewed:
        if dirty:
            sys.exit("reviewed proof checkout has uncommitted changes")
        try:
            reviewed_scope.check(candidate, reviewed)
        except (ValueError, subprocess.CalledProcessError) as error:
            sys.exit(str(error))
    OUT.mkdir(parents=True, exist_ok=True)
    for group in groups:
        (OUT / f"proofs-{group}.json").unlink(missing_ok=True)
    deps_ok, _ = python("check_lean_dependencies.py", output="dependencies.json")
    _, text = python("check_lean_sources.py", output="sources.json")
    sources = json.loads(text)
    generated, _ = python("generate_proof_files.py", "--check", output="generated.log")
    reg = reg_mod.load()
    documented = reg_mod.documented_functions()
    common = {
        "commit": candidate,
        "expected_commit": reviewed,
        "ci_run": os.environ.get("GITHUB_RUN_ID"),
        "ci_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "tree_modified": dirty,
        "lean": version,
        "recorded_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "registration": "lean/verification-scope.json",
        "statement_review": reg["statement_review"],
    }
    failed = not (deps_ok and sources["passed"] and generated)
    for group in groups:
        if group == "reference":
            result = check_reference(skip, sources, deps_ok, vectors)
        else:
            result = check_isa(group, skip, sources, deps_ok, reg, documented)
        result["steps"]["generated"] = generated
        result = {**common, **result}
        (OUT / f"proofs-{group}.json").write_text(json.dumps(result, indent=2) + "\n")
        step_values = [v for k, v in result["steps"].items()
                       if k not in ("audit_file_axioms", "registration_problems")]
        flat = [x for v in step_values for x in (v.values() if isinstance(v, dict) else [v])]
        failed |= any(x is False for x in flat)
        if group != "reference":
            proved = [f for f, r in result["functions"].items() if r.get("proved")]
            registered = [f for f, r in result["functions"].items() if r.get("registered")]
            failed |= len(proved) != len(registered)
            log(f"{group}: {len(proved)} of {len(registered)} registered functions pass every check: "
                + ", ".join(proved))
        log(f"wrote build/verification/proofs-{group}.json")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
