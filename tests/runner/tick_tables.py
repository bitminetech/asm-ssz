"""
Write the tick table of every documented function into the Results section
of its document (ARCHITECTURE.md section 10).

Usage: python3 -I tests/runner/tick_tables.py RESULTS_DIR BUILD_DIR [--proofs DIR]
Runs from the repo root.

- RESULTS_DIR holds results-<os>-<isa>.txt: the runner output of each target.
  Its "FUNCTION <name> PASS" lines give the functions whose vectors all passed.
- BUILD_DIR holds linux-<isa>/calls.txt from platform/check.py: the calls
  each function makes.

An OS cell gets a tick when that target's runner printed PASS for the
function. A function with no vectors of its own (an L0 helper) is tested
through the functions that call it: it gets a tick when every L2 function
that reaches it passed on that target. A missing results file leaves the
cells of its target empty.

- With --proofs, DIR holds proofs-<isa>.json from tests/runner/check_proofs.py,
  in any subfolder. The `equal` cell of a function and ISA gets a tick only when
  that file is from the commit being checked out, the function is registered,
  and its registration, statement, callees, axioms, kernel replay and built code
  checks all passed, the built code check on every supported OS of the ISA.
  Every other proof cell stays empty.
- It also writes the verification coverage table of docs/verification.md from
  lean/verification-scope.json and the same proof cells: one claim for each
  function and one for the library. Status: planned (no ISA registered),
  checked (every ISA ticked), needs recheck (a registered ISA not ticked) or
  in progress (the other cases).
"""

import glob
import json
import os
import re
import subprocess
import sys

OSES = ("linux", "windows", "macos")
ISAS = (("x86_64", "x86-64"), ("arm64", "ARM64"), ("riscv64", "RISC-V"))
SUPPORTED = {(o, i) for o in OSES for i, _ in ISAS} - {("windows", "riscv64"), ("macos", "riscv64")}
TICK = "✅"
MARKER = "<!-- CI generates the tick table for each function here. -->"


def documented():
    """[(path, [(function, role)])] in document order."""
    docs = []
    for path in sorted(glob.glob("docs/reference/*.md")):
        functions, current = [], None
        with open(path, encoding="utf-8") as f:
            for line in f:
                m = re.match(r"## Function `([^`]+)`", line)
                if m:
                    current = [m.group(1), None]
                    functions.append(current)
                elif line.startswith("## "):
                    current = None
                elif current:
                    m = re.match(r"- Role: (L[012])\.", line)
                    if m:
                        current[1] = m.group(1)
        if functions:
            docs.append((path, [tuple(f) for f in functions]))
    return docs


def passed(results_dir, os_name, isa):
    path = os.path.join(results_dir, f"results-{os_name}-{isa}.txt")
    if not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8", errors="replace") as f:
        return {m.group(1) for m in re.finditer(r"^FUNCTION (\S+) PASS\s*$", f.read(), re.M)}


def callers(build_dir, isa):
    """{callee: {callers}} from calls.txt."""
    graph = {}
    path = os.path.join(build_dir, f"linux-{isa}", "calls.txt")
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                caller, callee = line.split()
                graph.setdefault(callee, set()).add(caller)
    return graph


def reaching_l2(function, graph, roles):
    """The L2 functions that call function, directly or through others."""
    seen, todo, found = set(), [function], set()
    while todo:
        for caller in graph.get(todo.pop(), ()):
            if caller in seen:
                continue
            seen.add(caller)
            if roles.get(caller) == "L2":
                found.add(caller)
            todo.append(caller)
    return found


def tick(function, role, os_name, isa, results_dir, graph, roles):
    if (os_name, isa) not in SUPPORTED:
        return False
    ok = passed(results_dir, os_name, isa)
    if function in ok:
        return True
    if role == "L2":
        return False
    tested_by = reaching_l2(function, graph, roles)
    return bool(tested_by) and tested_by <= ok


PROOF_CHECKS = ("registration", "statement", "callees", "axioms", "kernel_replay")


def load_proofs(proofs_dir, commit, *, context=None):
    """{isa: result} of the proof results from this commit."""
    found = {}
    if not proofs_dir:
        return found
    for path in sorted(glob.glob(os.path.join(proofs_dir, "**", "proofs-*.json"), recursive=True)):
        with open(path, encoding="utf-8") as f:
            result = json.load(f)
        isa = result.get("isa")
        if isa not in dict(ISAS):
            continue
        if result.get("commit") != commit:
            print(f"{path}: from commit {result.get('commit')}, not {commit}; ignored")
            continue
        if context is not None and any(not value or result.get(key) != value for key, value in context.items()):
            print(f"{path}: proof result does not match this run and its reviewed revision; ignored")
            continue
        if isa in found:
            sys.exit(f"{path}: a second proof result for {isa}")
        found[isa] = result
    return found


def proved(function, isa, proofs):
    """True when every check of the function's `equal` passed on the ISA and on
    every supported OS of the ISA."""
    record = proofs.get(isa, {}).get("functions", {}).get(function)
    if not record or record.get("registered") is not True:
        return False
    checks = record.get("checks", {})
    if not all(checks.get(name) is True for name in PROOF_CHECKS):
        return False
    code = checks.get("built_code", {})
    return all(code.get(f"{o}-{isa}") is True for o in OSES if (o, isa) in SUPPORTED)


def table(function, role, results_dir, graphs, roles, proofs=None):
    lines = [f"### `{function}`", "", "| ISA | Linux | Windows | macOS | `equal` |", "|---|---|---|---|---|"]
    for isa, label in ISAS:
        cells = [TICK if tick(function, role, o, isa, results_dir, graphs[isa], roles) else "" for o in OSES]
        equal = TICK if proved(function, isa, proofs or {}) else ""
        lines.append("| " + " | ".join([label] + cells + [equal]) + " |")
    return "\n".join(lines)


COVERAGE = "docs/verification.md"
COVERAGE_START = "<!-- CI generates the coverage table here. -->"
COVERAGE_END = "<!-- End of the coverage table. -->"
SPEC = ("[ssz-specs v0.1.0](https://github.com/ethereum/ssz-specs/tree/7bce07ff7d51b1a3c66ff4e2bd3233ac248ede70/src/ssz), "
        "[EthLib@784bcca](https://github.com/ethereum/EthLib/tree/784bccaf1632af158cbe8fd7c056137cfd6c47b8)")
MODELS = {"x86_64": "[x86-64](models/x86-64.md)", "arm64": "[ARM64](models/arm64.md)",
          "riscv64": "[RISC-V](models/riscv64.md)"}


def status(function, registration, proofs):
    entries = [isa for isa, _ in ISAS if isa in registration["functions"][function]]
    ticked = [isa for isa in entries if proved(function, isa, proofs)]
    if not entries:
        return "planned"
    if len(ticked) == len(ISAS):
        return "checked"
    if len(ticked) < len(entries):
        return "needs recheck"
    return "in progress"


def coverage(registration, proofs, docs):
    """The coverage table rows of docs/verification.md."""
    where = {f: os.path.basename(path) for path, functions in docs for f, _ in functions}
    rows = ["| Claim | Scope | Spec versions | Model versions | Assumptions | Lean theorems | Status |",
            "|---|---|---|---|---|---|---|"]
    statuses = []
    for function, f in registration["functions"].items():
        entries = [isa for isa, _ in ISAS if isa in f]
        state = status(function, registration, proofs)
        statuses.append(state)
        link = f"[`{function}`](reference/{where.get(function, '')}#function-{function})"
        scope = "x86-64 and ARM64 on Linux, Windows and macOS; RISC-V on Linux"
        models = ", ".join(MODELS[isa] for isa in entries) or "—"
        assumptions = ", ".join(f"[{dict(ISAS)[isa]}](models/{MODELS[isa].split('(models/')[1][:-1]}#assumptions)"
                                for isa in entries) or "—"
        theorems = ", ".join(f"`{f[isa]['theorem']}`" for isa in entries) or "—"
        rows.append(f"| {link} meets its contract `{f['contract']}.spec` on every ISA. | {scope} | {SPEC} | "
                    f"{models} | {assumptions} | {theorems} | {state} |")
    library = "checked" if all(s == "checked" for s in statuses) else (
        "planned" if all(s == "planned" for s in statuses) else "in progress")
    rows.append("| The library is fully verified: checked `equal` proofs cover all of its code and the linked "
                f"`crypto_sha256`. | All {len(statuses)} functions, all 7 targets | {SPEC} | "
                f"{', '.join(MODELS.values())} | Each model's assumptions | Every theorem above | {library} |")
    return "\n".join(rows)


def write_coverage(proofs, docs):
    if not os.path.exists(COVERAGE):
        return
    with open("lean/verification-scope.json", encoding="utf-8") as f:
        registration = json.load(f)["equal"]
    with open(COVERAGE, encoding="utf-8") as f:
        text = f.read()
    start, end = text.find(COVERAGE_START), text.find(COVERAGE_END)
    if start < 0 or end < start:
        sys.exit(f"{COVERAGE}: no coverage table markers")
    new = (text[:start] + COVERAGE_START + "\n\n" + coverage(registration, proofs, docs) + "\n\n"
           + text[end:])
    if new != text:
        with open(COVERAGE, "w", encoding="utf-8") as f:
            f.write(new)
        print(f"updated {COVERAGE}")


def main(results_dir, build_dir, proofs_dir=None):
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() if proofs_dir else None
    context = None
    if os.environ.get("GITHUB_ACTIONS") == "true":
        context = {
            "expected_commit": os.environ.get("SSZ_EXPECTED_COMMIT"),
            "ci_run": os.environ.get("GITHUB_RUN_ID"),
            "ci_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        }
    proofs = load_proofs(proofs_dir, commit, context=context)
    docs = documented()
    roles = {f: r for _, functions in docs for f, r in functions}
    graphs = {isa: callers(build_dir, isa) for isa, _ in ISAS}
    for path, functions in docs:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        m = re.search(r"^## Results\n", text, re.M)
        if not m:
            sys.exit(f"{path}: no Results section")
        end = re.search(r"^## ", text[m.end():], re.M)
        rest = text[m.end() + end.start():] if end else ""
        tables = "\n\n".join(table(f, r, results_dir, graphs, roles, proofs) for f, r in functions)
        new = text[: m.end()] + "\n" + MARKER + "\n\n" + tables + "\n" + ("\n" + rest if rest else "")
        if new != text:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
            print(f"updated {path}")
    write_coverage(proofs, docs)


if __name__ == "__main__":
    args = sys.argv[1:]
    proofs_arg = None
    if len(args) == 4 and args[2] == "--proofs":
        proofs_arg = args[3]
        args = args[:2]
    if len(args) != 2:
        sys.exit("usage: tick_tables.py RESULTS_DIR BUILD_DIR [--proofs DIR]")
    main(args[0], args[1], proofs_arg)
