#!/usr/bin/env python3
"""Reject unpinned or modified imported Lean sources before checking proofs.

Mirrors tests/runner/check_lean_dependencies.py of asm-crypto. It checks:
- every Lake dependency is a Git package at an exact 40-hex pin and is unmodified;
- the vendored EthLib SSZ closure in lean/Imports/ethlib matches the SHA-256 of
  each file in lean/verification-scope.json, at the recorded EthLib commit,
  including the shared modules supplied by asm-crypto;
- the closure has no symbolic links and no unrecorded file;
- the closure and asm-crypto's ImportedEthLib name disjoint modules;
- asm-crypto's submodules (the ARM64 and Sail RISC-V models) are checked out
  at asm-crypto's gitlinks and unmodified;
- platform/deps.sh builds the asm-crypto commit that lake-manifest.json pins.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ETHLIB_PIN = "784bccaf1632af158cbe8fd7c056137cfd6c47b8"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


def modules(directory):
    return {p.relative_to(directory).with_suffix("").as_posix().replace("/", ".")
            for p in directory.rglob("*.lean")}


def check(root):
    manifest = json.loads((root / "lake-manifest.json").read_text())
    report = []
    for package in manifest["packages"]:
        if package["type"] != "git" or not re.fullmatch("[0-9a-f]{40}", package["rev"]):
            raise ValueError("every imported dependency must have an exact Git pin")
        name = package["name"].strip("«»")
        directory = root / manifest["packagesDir"] / name
        if git(directory, "rev-parse", "HEAD") != package["rev"]:
            raise ValueError(name + ": dependency revision differs from pin")
        if git(directory, "status", "--porcelain", "--untracked-files=all"):
            raise ValueError(name + ": imported dependency was modified")
        report.append({"name": name, "commit": package["rev"], "url": package["url"]})
    reference = json.loads((root / "lean/verification-scope.json").read_text())["reference"]
    if reference["commit"] != ETHLIB_PIN:
        raise ValueError("EthLib reference changed: review and register a new obligation")
    directory = root / reference["path"]
    entries = list(directory.rglob("*"))
    if any(entry.is_symlink() for entry in [directory, *entries]):
        raise ValueError("symbolic links in the imported EthLib closure are not permitted")
    files = {entry.relative_to(directory).as_posix(): hashlib.sha256(entry.read_bytes()).hexdigest()
             for entry in entries if entry.is_file()}
    if files != reference["files_sha256"]:
        extra = sorted(set(files) - set(reference["files_sha256"]))
        missing = sorted(set(reference["files_sha256"]) - set(files))
        changed = sorted(k for k in files.keys() & reference["files_sha256"].keys()
                         if files[k] != reference["files_sha256"][k])
        raise ValueError(f"imported EthLib SSZ closure differs from the pin: "
                         f"extra {extra}, missing {missing}, changed {changed}")
    crypto = root / manifest["packagesDir"] / "asm-crypto" / "lean/Imports/ethlib"
    overlap = modules(directory) & modules(crypto)
    if overlap:
        raise ValueError("modules given by both asm-crypto and asm-ssz: " + ", ".join(sorted(overlap)))
    base_files = reference["base_closure_sha256"]
    for name, digest in base_files.items():
        source = crypto / name
        if source.is_symlink() or hashlib.sha256(source.read_bytes()).hexdigest() != digest:
            raise ValueError(f"asm-crypto's {name} differs from the imported EthLib pin")
    report.append({"name": "EthLib", "commit": reference["commit"],
                   "url": reference["repository"], "path": reference["path"],
                   "files_sha256": files, "base_closure_sha256": base_files})
    # asm-crypto brings the ARM64 and Sail RISC-V models as Git submodules, which
    # Lake does not fetch: each must be checked out at asm-crypto's gitlink.
    crypto_root = root / manifest["packagesDir"] / "asm-crypto"
    status = subprocess.check_output(["git", "-C", str(crypto_root), "submodule", "status"], text=True)
    for line in status.splitlines():
        state, commit, path = line[0], line[1:].split()[0], line[1:].split()[1]
        if state != " ":
            raise ValueError(f"asm-crypto submodule {path}: run `git submodule update --init` "
                             f"in {crypto_root.relative_to(root)} (state {state!r})")
        if git(crypto_root / path, "status", "--porcelain", "--untracked-files=all"):
            raise ValueError(f"asm-crypto submodule {path} was modified")
        report.append({"name": "asm-crypto/" + path, "commit": commit})
    # One pin per dependency: platform/deps.sh builds the same asm-crypto commit.
    deps = re.search(r"^commit=([0-9a-f]{40})\s+# asm-crypto$", (root / "platform/deps.sh").read_text(), re.M)
    crypto_rev = next(p["rev"] for p in manifest["packages"] if p["name"].strip("«»") == "asm-crypto")
    if not deps or deps.group(1) != crypto_rev:
        raise ValueError("platform/deps.sh and lake-manifest.json pin different asm-crypto commits")
    return report


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    print(json.dumps(check(root), indent=2))
