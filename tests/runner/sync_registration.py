#!/usr/bin/env python3
"""
Sync the `equal` registration in lean/verification-scope.json with the proofs
that exist now (ARCHITECTURE.md section 8, Registration).

Usage, from any folder:
  python3 -I tests/runner/sync_registration.py            # write, then regenerate
  python3 -I tests/runner/sync_registration.py --check    # exit 1 when out of sync

A function and ISA is registered when all of these hold:
- the Lean sources declare Ssz.<ISA>.<function>.equal and its public trace
  theorem (`publicTrace` or `public_trace`) in that namespace;
- tests/runner/lean/Check<ISA>.lean has a `#print axioms` line for both.

The non vacuity witness (`Witness.nonvacuous` or `Example.nonvacuous`) is
registered when it is declared and audited the same way.

For an entry already registered, the reviewed statement (step_bound, machine,
facts) stays as it is: the CI statement check fails when the theorem no longer
has it. For a new entry, the step bound and machine come from the type of the
`equal` theorem in its source, `<Contract>.spec.Equal .<isa> <bound> <machine>`,
with every name written in full; an ARM64 machine that names the function's
offset in the image also gets the fact that ties that offset to the image. An
entry whose type has another form, or a
name that does not resolve to one declaration of this repo, is not registered;
the script lists it, for a hand-written entry.

The modules of an entry are its registered modules that still exist, plus the
modules that declare its theorems. Entries whose theorems are gone are removed.
After writing, it runs generate_proof_files.py.
"""

import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_registration as reg_mod  # noqa: E402

ROOT = reg_mod.ROOT
SOURCES = (ROOT / "lean/Reference", ROOT / "lean/Models", ROOT / "lean/Proofs", ROOT / "tests/runner/lean")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+([^\s:({\[]+)")
SCOPE = re.compile(r"^(?:noncomputable\s+)?(namespace|section|end)\b\s*([\w.']*)")
OPEN = re.compile(r"^open\s+(.*?)(\s+in)?\s*$")
IDENT = re.compile(r"(?<![\w.'])([A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*)")
PUBLIC = ("publicTrace", "public_trace")
WITNESS = ("Witness.nonvacuous", "Example.nonvacuous")


def strip_comments(text):
    """Text with line comments, nested block comments and strings blanked."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if depth:
            if two == "/-":
                depth, i = depth + 1, i + 2
            elif two == "-/":
                depth, i = depth - 1, i + 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif two == "/-":
            depth, i = 1, i + 2
        elif two == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            end = i + 1
            while end < len(text) and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            out.append('""')
            i = end + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


class Index:
    """Declarations of this repo's Lean sources: full name -> (module, file, line,
    namespace, opens) and the theorem types needed for new entries."""

    def __init__(self):
        self.decls = {}
        for base in SOURCES:
            for path in sorted(base.rglob("*.lean")):
                if ".lake" in path.parts:
                    continue
                self.scan(base, path)
        self.namespaces = {".".join(n.split(".")[:k]) for n in self.decls for k in range(1, n.count(".") + 1)}

    def scan(self, base, path):
        module = path.relative_to(base).with_suffix("").as_posix().replace("/", ".")
        lines = strip_comments(path.read_text(encoding="utf-8")).splitlines()
        stack = []          # [(kind, name parts, opens)]
        pending = []        # opens of `open ... in`
        for number, line in enumerate(lines):
            m = SCOPE.match(line)
            if m:
                kind, name = m.groups()
                if kind == "end":
                    if stack:
                        stack.pop()
                else:
                    stack.append((kind, name.split(".") if kind == "namespace" and name else [], []))
                continue
            m = OPEN.match(line)
            if m:
                names = [n for n in m.group(1).split() if not n.startswith("(")]
                if m.group(2):
                    pending = names
                elif stack:
                    stack[-1][2].extend(names)
                else:
                    stack.append(("file", [], names))
                continue
            m = DECL.match(line)
            if not m:
                continue
            ns = [p for s in stack for p in s[1]]
            name = m.group(2)
            full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(ns + [name])
            opens = [o for s in stack for o in s[2]] + pending
            pending = []
            self.decls.setdefault(full, (module, path, number, ns, opens, lines))

    def type_of(self, full):
        """The source text between the declaration name and `:=`, or None."""
        _, _, number, _, _, lines = self.decls[full]
        text = "\n".join(lines[number:number + 40])
        name = full.split(".")[-1]
        m = re.search(rf"\b{re.escape(name)}\b(.*?):=", text, re.S)
        if not m:
            return None
        head = m.group(1).strip()
        return head[1:].strip() if head.startswith(":") else None   # binders before `:` give None

    def resolve_namespace(self, name, ns):
        found = [".".join(ns[:k] + [name]) for k in range(len(ns), -1, -1)]
        return [n for n in found if n in self.namespaces]

    def resolve(self, ident, ns, opens):
        """The full name of an identifier as Lean resolves it: the longest prefix
        that names a declaration, in the namespace, at the root or in an open
        namespace; the rest are projections. None when absent or ambiguous."""
        parts = ident.split(".")
        open_ns = [o for name in opens for o in self.resolve_namespace(name, ns)]
        for k in range(len(parts), 0, -1):
            head, rest = ".".join(parts[:k]), parts[k:]
            found = [".".join(ns[:j] + [head]) for j in range(len(ns), 0, -1)]
            found = [n for n in found if n in self.decls]
            if not found and head in self.decls:
                found = [head]
            if not found:
                found = [f"{o}.{head}" for o in open_ns if f"{o}.{head}" in self.decls]
            found = list(dict.fromkeys(found))
            if len(found) == 1:
                return ".".join([found[0]] + rest)
            if found:
                return None
        return None


def statement_from_source(index, theorem, contract, isa):
    """(step_bound, machine) from the type of the `equal` theorem, or a reason."""
    type_text = index.type_of(theorem)
    if type_text is None:
        return None, "the type of the theorem is not `: <type>` with no binders"
    _, _, _, ns, opens, _ = index.decls[theorem]
    bad = []

    def qualify(m):
        full = index.resolve(m.group(1), ns, opens)
        if full is None:
            bad.append(m.group(1))
            return m.group(1)
        return full

    if re.search(r"\bfun\b|[∀∃λ]", type_text):
        return None, "the type has binders"
    text = " ".join(IDENT.sub(qualify, type_text).split())
    if bad:
        return None, "names that do not resolve to one declaration: " + ", ".join(sorted(set(bad)))
    head = f"{contract}.spec.Equal .{isa} "
    if not text.startswith(head):
        return None, f"the type does not start with {head.strip()}: {text}"
    atoms, depth, current = [], 0, ""
    for ch in text[len(head):]:
        if ch == " " and depth == 0:
            if current:
                atoms.append(current)
            current = ""
            continue
        depth += {"(": 1, ")": -1}.get(ch, 0)
        current += ch
    if current:
        atoms.append(current)
    if len(atoms) != 2:
        return None, f"expected a step bound and a machine after {head.strip()}: {text}"
    bound, machine = atoms
    if machine.startswith("(") and machine.endswith(")"):
        machine = machine[1:-1]
    return (bound, machine), None


def audited(isa):
    text = (ROOT / f"tests/runner/lean/Check{reg_mod.NAMESPACE[isa]}.lean").read_text(encoding="utf-8")
    return set(re.findall(r"(?m)^#print axioms\s+(\S+)", strip_comments(text)))


def sync(reg, index):
    """The new registration and a report: (reg, added, removed, kept, skipped)."""
    added, removed, kept, skipped = [], [], [], []
    for isa in reg_mod.ISAS:
        ns = reg_mod.NAMESPACE[isa]
        printed = audited(isa)
        for function, f in reg["functions"].items():
            space = f"Ssz.{ns}.{function}"
            theorem = f"{space}.equal"
            public = next((f"{space}.{p}" for p in PUBLIC if f"{space}.{p}" in index.decls
                           and f"{space}.{p}" in printed), None)
            witness = next((f"{space}.{w}" for w in WITNESS if f"{space}.{w}" in index.decls
                            and f"{space}.{w}" in printed), None)
            proved = theorem in index.decls and theorem in printed and public is not None
            old = f.get(isa)
            if not proved:
                if old:
                    del f[isa]
                    removed.append(f"{function} on {isa}")
                continue
            entry = dict(old) if old else {"theorem": theorem}
            if not old:
                statement, reason = statement_from_source(index, theorem, f["contract"], isa)
                if statement is None:
                    skipped.append(f"{function} on {isa}: {reason}")
                    continue
                entry["step_bound"], entry["machine"] = statement
                offset = re.fullmatch(r"Ssz\.ARM64\.Contract\.machine \S+ (\d+) .*", entry["machine"])
                if isa == "arm64" and offset:
                    # The ARM64 machine names the function's offset in the image.
                    entry["facts"] = [f'(Ssz.ARM64.findFunction? "{function}").map (·.offset) = some {offset[1]}']
            declared = [index.decls[n][0] for n in (theorem, public, witness) if n]
            existing = [m for m in entry.get("modules", [])
                        if (ROOT / "lean/Proofs" / (m.replace(".", "/") + ".lean")).exists()]
            entry["public_trace"] = public
            entry["modules"] = list(dict.fromkeys(existing + declared))
            if witness:
                entry["non_vacuity"] = witness
            else:
                entry.pop("non_vacuity", None)
            order = ["theorem", "step_bound", "machine", "public_trace", "modules", "facts", "non_vacuity"]
            f[isa] = {k: entry[k] for k in order if k in entry}
            (kept if old else added).append(f"{function} on {isa}")
        # Keep the ISA keys in the order of reg_mod.ISAS after the contract.
    for function, f in reg["functions"].items():
        reg["functions"][function] = {k: f[k] for k in ["contract", *reg_mod.ISAS] if k in f}
    return reg, added, removed, kept, skipped


def main(check):
    scope = json.loads(reg_mod.SCOPE.read_text())
    before = json.dumps(scope["equal"], sort_keys=True)
    reg, added, removed, kept, skipped = sync(scope["equal"], Index())
    for isa in reg_mod.ISAS:
        names = [f for f, _ in reg_mod.entries(reg, isa)]
        print(f"{reg_mod.LABEL[isa]}: {len(names)} registered: " + ", ".join(names))
    for line in added:
        print("added: " + line)
    for line in removed:
        print("removed: " + line)
    for line in skipped:
        print("not registered, needs a hand-written entry: " + line)
    changed = json.dumps(reg, sort_keys=True) != before
    problems = reg_mod.problems(reg, reg_mod.documented_functions())
    for p in problems:
        print("registration problem: " + p)
    if check:
        if changed:
            sys.exit("the registration is out of sync; run python3 -I tests/runner/sync_registration.py")
        print("the registration is in sync")
        return
    if changed:
        scope["equal"] = reg
        reg_mod.SCOPE.write_text(json.dumps(scope, indent=2, ensure_ascii=False) + "\n")
        print("wrote lean/verification-scope.json")
    subprocess.run([sys.executable, "-I", str(ROOT / "tests/runner/generate_proof_files.py")], check=True)


if __name__ == "__main__":
    main("--check" in sys.argv[1:])
