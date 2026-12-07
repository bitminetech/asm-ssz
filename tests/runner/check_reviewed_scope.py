"""Bind the reviewed proof checkout to the candidate libraries built by CI."""

import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
REVISION = re.compile(r"[0-9a-f]{40}")
FIXED = (
    ".github/workflows/ci.yml",
    "asm",
    "bench",
    "docs/models",
    "include",
    "lake-manifest.json",
    "lakefile.toml",
    "lean",
    "lean-toolchain",
    "platform",
    "tests",
)
RESULT_ROW = re.compile(
    r"^(\| (?:x86-64|ARM64|RISC-V) \|)(?: (?:✅)? \|){4}$", re.M,
)
COVERAGE = re.compile(
    r"(?ms)(^<!-- CI generates the coverage table here\. -->\n).*?"
    r"(^<!-- End of the coverage table\. -->$)",
)


def git(*args, root):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True)


def requirements(path, contents):
    if path == "docs/verification.md":
        return COVERAGE.sub(r"\1\2", contents)
    return RESULT_ROW.sub(r"\1  |  |  |  |", contents)


def check(candidate, reviewed, root=ROOT):
    if not REVISION.fullmatch(candidate) or not REVISION.fullmatch(reviewed):
        raise ValueError("candidate and reviewed revisions must be full commit IDs")
    if git("rev-parse", "HEAD", root=root).strip() != reviewed:
        raise ValueError("proof checks must run from the independently selected checkout")
    changed = git("diff", "--name-only", reviewed, candidate, "--", *FIXED, root=root)
    if changed:
        raise ValueError("candidate differs from the reviewed proof inputs:\n" + changed)

    docs = set()
    for revision in (candidate, reviewed):
        docs.update(git("ls-tree", "-r", "--name-only", revision, "--",
                        "docs/reference", "docs/verification.md", root=root).splitlines())
    for path in sorted(docs):
        checked = git("show", f"{reviewed}:{path}", root=root)
        built = git("show", f"{candidate}:{path}", root=root)
        if requirements(path, checked) != requirements(path, built):
            raise ValueError(f"{path} differs from the reviewed requirements")
