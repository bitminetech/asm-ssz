#!/usr/bin/env python3
"""Check the x86-64 Lean image of asm-ssz against the built objects.

For Linux, Windows and macOS (ARCHITECTURE.md section 8, Built code):
- ssz.o in libasm-ssz.a equals the standalone ssz.o;
- the function symbols have the same offsets as the Lean routines;
- after the local relocations are applied, .text equals the Lean image byte
  for byte, including alignment bytes and the zero hash table;
- the only external relocations are the rel32 operands of the two calls to
  crypto_sha256, at the offsets in `shaFields`;
- the call targets decoded at the checked instruction starts agree with the
  native build's call graph;
- the linked sha256.o is the object that the pinned asm-crypto checks against the
  image of its theorem Crypto.X86_64.sha256.equal, and its .text starts with
  that image, with crypto_sha256 at offset zero;
- the .text section of ssz.o has alignment at least 8 and the zero root table
  offset in the image is a multiple of 8, so a linked image puts the table at
  a multiple of 8, as the proofs of ssz_hash_tree_root and ssz_build_proof
  assume;
- the corresponding linked runner contains those images in executable
  sections, with both rel32 fields resolving directly to the checked SHA image.
The load mapping is: .text at a base address, crypto_sha256 at its own base
address, and each field in `shaFields` holds crypto_sha256 - (field + 4).
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate_x86_64_ssz_image as gen  # noqa: E402
from check_arm64_ssz_artifacts import find_unique, linked_sections  # noqa: E402
import text_alignment  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
CRYPTO = ROOT / ".lake/packages/asm-crypto"
TARGETS = ("linux", "windows", "macos")


def require(condition, message):
    if not condition:
        raise SystemExit("x86-64 ssz artifacts: " + message)


def archive_members(data):
    require(data[:8] == b"!<arch>\n", "not an archive")
    offset, members = 8, {}
    while offset < len(data):
        header = data[offset:offset + 60]
        require(header[58:] == b"`\n", "invalid archive header")
        size = int(header[48:58])
        body = data[offset + 60:offset + 60 + size]
        name = header[:16].decode("ascii").strip()
        if name.startswith("#1/"):
            length = int(name[3:])
            name, body = body[:length].rstrip(b"\0").decode("ascii"), body[length:]
        name = name.rstrip("/") if name not in ("/", "//") else name
        if name not in ("/", "//", "__.SYMDEF", "__.SYMDEF SORTED"):
            require(name not in members, "duplicate archive member " + name)
            members[name] = body
        offset += 60 + size + size % 2
    return members


def crypto_identities():
    path = CRYPTO / "tests/runner/check_x86_sha256_artifacts.py"
    text = path.read_text()
    found = dict(re.findall(r'"(linux|macos|windows)": \("([0-9a-f]{64})"', text))
    require(set(found) == set(TARGETS), "cannot read the asm-crypto object identities")
    return found


def crypto_image():
    text = (CRYPTO / "lean/Models/X86SHA256Image.lean").read_text()
    body = text[text.index("#[") + 2:text.index("]")]
    return bytes(int(v, 16) for v in re.findall(r"0x([0-9a-f]{2})", body))


def lean_layout():
    text = gen.IMAGE.read_text()
    routines = {m[0]: int(m[1], 16) for m in re.findall(r'⟨"(ssz_\w+)", 0x([0-9a-f]+), #\[', text)}
    fields = [int(v, 16) for v in re.findall(r"0x([0-9a-f]+)", re.search(r"def shaFields : List Nat := \[(.*)\]", text)[1])]
    zero = int(re.search(r"^def zeroHashesOffset : Nat := 0x([0-9a-f]+)$", text, re.M)[1], 16)
    return text, routines, fields, zero


def check_linked(runner, text, fields, sha_image):
    sections = linked_sections(runner, "x86_64")
    base, linked = find_unique(sections, text, fields, "ssz text")
    sha, _ = find_unique(sections, sha_image, [], "crypto_sha256 image")
    require(base % 8 == 0, "linked SSZ code alignment")
    for field in fields:
        require(linked[field - 1] == 0xe8, "linked relocation is not a CALL rel32")
        displacement, = struct.unpack_from("<i", linked, field)
        require(base + field + 4 + displacement == sha, "linked CALL does not reach crypto_sha256")
    return base, sha


def modeled_calls(pieces, fields):
    entries = {start: name for name, start, _ in pieces if name in gen.FUNCTIONS}
    graph, extern = set(), set()
    for caller, start, code in pieces:
        if caller not in gen.FUNCTIONS:
            continue
        certificate = (gen.COVERAGE / (gen.camel(caller.removeprefix("ssz_")) + ".lean")).read_text()
        chunks = re.findall(r"^def part\d+ : List Nat := \[([^\]]*)\]$", certificate, re.M)
        offsets = [int(value, 16) for chunk in chunks for value in re.findall(r"0x[0-9a-f]+", chunk)]
        require(offsets and offsets[0] == 0 and offsets[-1] < len(code) and offsets == sorted(set(offsets)),
                caller + ": invalid instruction start certificate")
        for off, end in zip(offsets, offsets[1:] + [len(code)]):
            opcode = off + (0x40 <= code[off] <= 0x4f)
            if opcode >= end or code[opcode] != 0xe8:
                continue
            require(opcode + 5 == end, caller + ": invalid CALL rel32 width")
            field = start + opcode + 1
            if field in fields:
                require(opcode == off, caller + ": unexpected prefix at external call")
                extern.add(field)
                graph.add((caller, "crypto_sha256"))
            else:
                displacement, = struct.unpack_from("<i", code, opcode + 1)
                callee = entries.get(start + end + displacement)
                require(callee is not None, caller + ": call does not resolve to a routine entry")
                graph.add((caller, callee))
    require(extern == set(fields), "instruction starts omit an external call site")
    return graph


def check(build):
    lean, routines, fields, zero = lean_layout()
    linux_obj, sizes = gen.read_elf((build / "linux-x86_64/ssz.o").read_bytes())
    linux_text, linux_extern, pieces = gen.layout(linux_obj, sizes)
    require(gen.lean_source(linux_text, linux_extern, pieces) == lean, "Image.lean is not generated from the Linux object")
    calls = (build / "linux-x86_64/calls.txt").read_text().splitlines()
    require(modeled_calls(pieces, fields) == {tuple(line.split()) for line in calls if line},
            "call graph differs from calls.txt")
    identities = crypto_identities()
    sha_image = crypto_image()
    require(len(sha_image) == 1200, "unexpected asm-crypto image size")
    reports = []
    for target in TARGETS:
        folder = build / (target + "-x86_64")
        standalone = (folder / "ssz.o").read_bytes()
        members = archive_members((folder / "libasm-ssz.a").read_bytes())
        require(members.get("ssz.o") == standalone, target + ": archive ssz.o differs from ssz.o")
        obj = gen.read_object(standalone)
        try:
            alignment = text_alignment.check(standalone, zero, target)
        except ValueError as error:
            require(False, str(error))
        text, extern = gen.resolve(obj)
        require(text == linux_text, target + ": resolved .text differs from the Lean image")
        require(extern == fields == linux_extern, target + ": crypto_sha256 call sites differ")
        require(obj.symbols == routines, target + ": function offsets differ from the Lean routines")
        sha = (folder / "sha256.o").read_bytes()
        require(hashlib.sha256(sha).hexdigest() == identities[target], target + ": sha256.o is not the checked object")
        sha_obj = gen.read_object(sha)
        require(sha_obj.defined.get("crypto_sha256") == 0, target + ": crypto_sha256 is not at offset zero")
        require(sha_obj.text[:1200] == sha_image, target + ": sha256.o text differs from the asm-crypto image")
        runner_name = "runner.exe" if target == "windows" else "runner"
        runner_file = folder / runner_name
        require(runner_file.is_file(), target + ": missing linked " + runner_name)
        runner = runner_file.read_bytes()
        base, sha_address = check_linked(runner, text, fields, sha_image)
        reports.append({
            "target": target + "-x86_64",
            "ssz_object_sha256": hashlib.sha256(standalone).hexdigest(),
            "text_bytes": len(text),
            "text_sha256": hashlib.sha256(text).hexdigest(),
            "relocations": len(obj.relocations),
            "text_alignment": alignment,
            "zero_table_offset": "0x%x" % zero,
            "sha_fields": ["0x%x" % f for f in extern],
            "sha256_object_sha256": identities[target],
            "runner_sha256": hashlib.sha256(runner).hexdigest(),
            "runner_ssz_address": hex(base),
            "runner_crypto_sha256_address": hex(sha_address),
        })
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    print(json.dumps(check(parser.parse_args().build), indent=2))
