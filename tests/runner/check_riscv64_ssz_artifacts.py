#!/usr/bin/env python3
"""Check the Linux RV64GC asm-ssz build against the Lean image (ARCHITECTURE.md section 8, Built code).

The Lean image lean/Models/SszModels/RISCV64/Image.lean holds the linked asm-ssz
code as the runner and bench executables place it, from its first function up to
crypto_sha256, and the symbol and relocation tables of build/linux-riscv64/ssz.o.
This script checks:

- The generated Lean image, listing and Sail decode certificates are up to date
  with the build (the generator in --check mode).
- ssz.o has exactly the recorded functions, bindings, .text size and relocations,
  and libasm-ssz.a holds exactly that ssz.o.
- The Lean routines tile the image from offset 0 to the crypto_sha256 offset, and
  the runner and the bench hold exactly those bytes, followed by the crypto_sha256
  image of the checked asm-crypto proof (Models/RISCV64SHA256Image.lean).
- sha256.o defines crypto_sha256 at the start of its .text.
- Every relocation of ssz.o resolves in the linked code to its target: a walk over
  the object and linked instructions of each function maps object offsets to
  linked offsets, accepting only linker relaxation of a call (AUIPC + JALR to JAL).
- The call sites recorded in Lean are the calls of calls.txt.
- The zero table holds the 65 SHA-256 zero subtree roots.
- With --lld, a fresh link of libasm-ssz.a and sha256.o gives the same image.
- The .text section of ssz.o has alignment at least 8, the image starts at its
  offset 0, and the zero root table offset in the image is a multiple of 8, so a
  linked image puts the table at a multiple of 8, as the proofs of
  ssz_hash_tree_root and ssz_build_proof assume.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate_riscv64_ssz_image as gen  # noqa: E402
import text_alignment  # noqa: E402
from generate_riscv64_ssz_image import (  # noqa: E402
    EXTERN, FUNCTIONS, SHA_IMAGE_BYTES, ZERO_TABLE_BYTES, Elf, bits, linked_layout, listing, require,
    signed)

ROOT = Path(__file__).resolve().parents[2]
IMAGE = ROOT / "lean/Models/SszModels/RISCV64/Image.lean"
SHA_IMAGE = ROOT / ".lake/packages/asm-crypto/lean/Models/RISCV64SHA256Image.lean"


# ---------------------------------------------------------------- Lean files

def lean_bytes(text):
    return bytes(int(b, 16) for b in re.findall(r"0x([0-9a-f]{2})\b", text))


def lean_image():
    text = IMAGE.read_text(encoding="utf-8")
    routines = []
    for name, offset, body in re.findall(
            r'^def (\w+) : Routine := ⟨"\w+", 0x([0-9a-f]+), #\[\n([\s\S]*?)\n\]⟩', text, re.M):
        routines.append((name, int(offset, 16), lean_bytes(body)))
    order = re.search(r"^def routines : List Routine := \[(.*)\]$", text, re.M)[1].split(", ")
    require([r[0] for r in routines] == order, "routine list differs from the routine definitions")
    symbols = [(n, int(o, 16), int(s, 16), e == "true") for n, o, s, e in re.findall(
        r'^  ⟨"(\w+)", 0x([0-9a-f]+), 0x([0-9a-f]+), (true|false)⟩', text, re.M)]
    relocations = [(int(o, 16), k, t, int(a)) for o, k, t, a in re.findall(
        r'^  ⟨0x([0-9a-f]+), "(\w+)", "([\w.$]*)", (-?\d+)⟩', text, re.M)]
    calls = [(a, int(o, 16), b) for a, o, b in re.findall(
        r'^  \("(\w+)", 0x([0-9a-f]+), "(\w+)"\)', text, re.M)]
    sha = int(re.search(r"^def shaOffset : Nat := 0x([0-9a-f]+)", text, re.M)[1], 16)
    text_bytes = int(re.search(r"^def objectTextBytes : Nat := 0x([0-9a-f]+)", text, re.M)[1], 16)
    return dict(routines=routines, symbols=symbols, relocations=relocations, calls=calls,
                sha_offset=sha, text_bytes=text_bytes)


def sha_model():
    text = SHA_IMAGE.read_text(encoding="utf-8")
    image = lean_bytes(re.search(r"^def image : Array UInt8 := #\[([\s\S]*?)^\]", text, re.M)[1])
    code_end = int(re.search(r"def codeEnd : Nat := (0x[\da-fA-F]+)", text)[1], 16)
    require(len(image) == SHA_IMAGE_BYTES, "unexpected asm-crypto SHA-256 image size")
    return image, code_end


# ---------------------------------------------------------------- Checks

def archive_members(data):
    require(data[:8] == b"!<arch>\n", "libasm-ssz.a is not an ar archive")
    offset, members = 8, []
    while offset < len(data):
        header = data[offset:offset + 60]
        require(len(header) == 60 and header[58:60] == b"`\n", "invalid archive header")
        name, size = header[:16].decode("ascii").strip(), int(header[48:58])
        members.append((name, data[offset + 60:offset + 60 + size]))
        offset += 60 + size + (size & 1)
    return members


def check_object(build, model):
    directory = build / "linux-riscv64"
    obj = (directory / "ssz.o").read_bytes()
    members = [m for m in archive_members((directory / "libasm-ssz.a").read_bytes()) if m[0] not in ("/", "//")]
    require(len(members) == 1 and members[0][0] == "ssz.o/" and members[0][1] == obj,
            "libasm-ssz.a must hold exactly ssz.o")
    layout = gen.object_layout(directory / "ssz.o")
    require(len(layout["text"]) == model["text_bytes"], "object .text size differs from Lean")
    symbols = [(n, f["offset"], f["size"], f["exported"])
               for n, f in sorted(layout["functions"].items(), key=lambda x: x[1]["offset"])]
    require(symbols == model["symbols"], "object function symbols differ from Lean")
    relocations = [(r["offset"], r["kind"], r["target"], r["addend"]) for r in layout["relocations"]]
    require(relocations == model["relocations"], "object relocations differ from Lean")
    return obj, layout


def check_tiling(model):
    cursor, image = 0, b""
    for name, offset, data in model["routines"]:
        require(offset == cursor, f"routine {name} does not start where the previous one ends")
        image += data
        cursor += len(data)
    require(cursor == model["sha_offset"], "routines do not end at crypto_sha256")
    return image


def check_linked(build, model, image, sha_image):
    directory = build / "linux-riscv64"
    results = {}
    for executable in ("runner", "bench"):
        layout = linked_layout(directory / executable)
        require(layout["image"] == image, f"{executable} asm-ssz image differs from Lean")
        require(layout["sha_offset"] == model["sha_offset"], f"{executable} crypto_sha256 offset differs")
        require(layout["sha_image"] == sha_image, f"{executable} crypto_sha256 image differs from asm-crypto")
        for name, offset, data in model["routines"]:
            if name in FUNCTIONS:
                f = layout["functions"][name]
                require((f["offset"], f["size"]) == (offset, len(data)), f"{executable}: {name} placement")
        results[executable] = layout["base"]
    return results


def check_sha_object(build, sha_image, code_end):
    elf = Elf((build / "linux-riscv64/sha256.o").read_bytes())
    text = elf.contents(elf.section(".text"))
    # sha256.o is relaxable, so only its linked bytes (checked above) match the image.
    require(len(text) >= code_end, "sha256.o .text is shorter than the asm-crypto code")
    require(any(s["name"] == EXTERN and s["type"] == 2 and s["value"] == 0 for s in elf.symbols()),
            "sha256.o does not define crypto_sha256 at its start")


def check_alignment(obj, model):
    """The image starts at .text offset 0, and the text alignment and zero table offset."""
    require(model["routines"][0][1] == 0 and model["symbols"][0][1] == 0, "the image does not start at .text offset 0")
    zero = [offset for name, offset, _ in model["routines"] if name == "zeroTable"]
    require(len(zero) == 1, "missing zero table")
    try:
        return text_alignment.check(obj, zero[0], "linux-riscv64"), zero[0]
    except ValueError as error:
        require(False, str(error))


def check_zero_table(model):
    table = [data for name, _, data in model["routines"] if name == "zeroTable"]
    require(len(table) == 1 and len(table[0]) == ZERO_TABLE_BYTES, "missing zero table")
    node, expected = bytes(32), b""
    for _ in range(65):
        expected += node
        node = hashlib.sha256(node + node).digest()
    require(table[0] == expected, "zero table is not the SHA-256 zero subtree roots")


def instruction_target(word, width, offset):
    """Target offset of a linked PC-relative instruction, or None."""
    if width == 2:
        quadrant, funct3 = word & 3, word >> 13
        if quadrant == 1 and funct3 == 5:
            return offset + signed((bits(word, 12, 12) << 11) | (bits(word, 11, 11) << 4)
                                   | (bits(word, 10, 9) << 8) | (bits(word, 8, 8) << 10)
                                   | (bits(word, 7, 7) << 6) | (bits(word, 6, 6) << 7)
                                   | (bits(word, 5, 3) << 1) | (bits(word, 2, 2) << 5), 12)
        if quadrant == 1 and funct3 in (6, 7):
            return offset + signed((bits(word, 12, 12) << 8) | (bits(word, 11, 10) << 3)
                                   | (bits(word, 6, 5) << 6) | (bits(word, 4, 3) << 1)
                                   | (bits(word, 2, 2) << 5), 9)
        return None
    opcode = word & 0x7f
    if opcode == 0x63:
        return offset + signed((bits(word, 31, 31) << 12) | (bits(word, 7, 7) << 11)
                               | (bits(word, 30, 25) << 5) | (bits(word, 11, 8) << 1), 13)
    if opcode == 0x6f:
        return offset + signed((bits(word, 31, 31) << 20) | (bits(word, 19, 12) << 12)
                               | (bits(word, 20, 20) << 11) | (bits(word, 30, 21) << 1), 21)
    return None


def masked(word, width):
    """The instruction with its relocated immediate fields cleared."""
    if width == 2:
        return word & 0xe003
    opcode = word & 0x7f
    if opcode in (0x63, 0x23):
        return word & 0x01fff07f
    if opcode in (0x6f, 0x17, 0x37):
        return word & 0xfff
    if opcode in (0x13, 0x03, 0x67):
        return word & 0xfffff
    return word


def object_instructions(text, start, end):
    offset, result = start, []
    while offset < end:
        width = 4 if text[offset] & 3 == 3 else 2
        result.append((offset, width, int.from_bytes(text[offset:offset + width], "little")))
        offset += width
    require(offset == end, "object function does not end on an instruction boundary")
    return result


def check_relocations(build, obj_layout, model):
    """Walk object and linked code together and resolve every relocation."""
    elf = Elf((build / "linux-riscv64/ssz.o").read_bytes())
    text = obj_layout["text"]
    labels = {s["name"]: s["value"] for s in elf.symbols()
              if s["shndx"] == elf.sections.index(elf.section(".text")) and s["name"]}
    routines = {name: (offset, data) for name, offset, data in model["routines"]}
    relocs = {}
    for r in obj_layout["relocations"]:
        relocs.setdefault(r["offset"], []).append(r)
    mapping = {}
    pending = []
    for name in FUNCTIONS:
        f = obj_layout["functions"][name]
        linked_offset, code = routines[name]
        objs = object_instructions(text, f["offset"], f["offset"] + f["size"])
        linked = [(o + linked_offset, w, word) for o, w, word, *_ in listing(code)]
        i = j = 0
        while i < len(objs):
            o, w, word = objs[i]
            require(j < len(linked), f"{name}: linked code ends early")
            lo, lw, lword = linked[j]
            mapping[o] = lo
            kinds = [r["kind"] for r in relocs.get(o, [])]
            if "R_RISCV_CALL_PLT" in kinds:
                require("R_RISCV_RELAX" in kinds and lw == 4 and lword & 0xfff == 0x0ef,
                        f"{name}+{o - f['offset']:#x}: call not relaxed to JAL ra")
                call = [r for r in relocs[o] if r["kind"] == "R_RISCV_CALL_PLT"][0]
                pending.append((name, lo, instruction_target(lword, 4, lo), call["target"], call["addend"]))
                mapping[o + 4] = None
                i += 2
                j += 1
                continue
            require(w == lw, f"{name}+{o - f['offset']:#x}: width changed")
            if kinds:
                require(masked(word, w) == masked(lword, w), f"{name}+{o - f['offset']:#x}: opcode changed")
                for r in relocs[o]:
                    if r["kind"] in ("R_RISCV_BRANCH", "R_RISCV_RVC_BRANCH", "R_RISCV_RVC_JUMP", "R_RISCV_JAL"):
                        pending.append((name, lo, instruction_target(lword, w, lo), r["target"], r["addend"]))
                    elif r["kind"] == "R_RISCV_PCREL_HI20":
                        lo_word = linked[j + 1][2]
                        value = (signed(lword >> 12, 20) << 12) + signed(lo_word >> 20, 12)
                        pending.append((name, lo, lo + value, r["target"], r["addend"]))
                    elif r["kind"] == "R_RISCV_RELAX":
                        continue
                    elif r["kind"] == "R_RISCV_PCREL_LO12_I":
                        require(r["target"] in labels and mapping.get(labels[r["target"]]) == lo - 4,
                                f"{name}: PCREL_LO12 does not follow its AUIPC")
                    else:
                        require(False, f"unexpected relocation {r['kind']} inside {name}")
            else:
                require(word == lword, f"{name}+{o - f['offset']:#x}: unrelocated bytes changed")
            i += 1
            j += 1
        require(j == len(linked), f"{name}: linked code has extra instructions")
        mapping[f["offset"] + f["size"]] = linked_offset + len(code)
    for r in obj_layout["relocations"]:
        require(r["kind"] == "R_RISCV_ALIGN" or r["offset"] in mapping,
                f"relocation at {r['offset']:#x} is not at an instruction")
        require(r["kind"] != "R_RISCV_ALIGN" or not any(
            f["offset"] <= r["offset"] < f["offset"] + f["size"] for f in obj_layout["functions"].values()),
                f"alignment relocation inside a function at {r['offset']:#x}")
    zero_linked = routines["zeroTable"][0]
    for name, at, target, symbol, addend in pending:
        if symbol in FUNCTIONS:
            expected = routines[symbol][0]
        elif symbol == EXTERN:
            expected = model["sha_offset"]
        else:
            require(symbol in labels, f"unknown relocation target {symbol}")
            value = labels[symbol] + addend
            addend = 0
            if value in mapping and mapping[value] is not None:
                expected = mapping[value]
            else:
                require(text[value:value + ZERO_TABLE_BYTES] == routines["zeroTable"][1],
                        f"{name}: target {symbol} is neither code nor the zero table")
                expected = zero_linked
        require(addend == 0 and target == expected,
                f"{name}: relocation to {symbol} resolves to {target:#x}, expected {expected:#x}")
    return len(pending)


def check_calls(build, model):
    graph = sorted({(a, b) for a, _, b in model["calls"]})
    recorded = sorted(tuple(line.split()) for line in (build / "linux-riscv64/calls.txt").read_text().splitlines()
                      if line.strip())
    require(graph == recorded, "Lean call sites differ from calls.txt")


def check_lld(build, lld, image, sha_image, model):
    directory = build / "linux-riscv64"
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp) / "ssz"
        exports = [arg for name in sorted(gen.EXPORTS) for arg in ("-u", name)]
        subprocess.run([lld, "-m", "elf64lriscv", "-e", "ssz_serialize", *exports, "-o", out,
                        directory / "libasm-ssz.a", directory / "sha256.o"], check=True)
        layout = linked_layout(out)
    require(layout["image"] == image and layout["sha_image"] == sha_image
            and layout["sha_offset"] == model["sha_offset"], "fresh ld.lld link differs from Lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--lld", help="ld.lld to use for a fresh link (optional)")
    args = parser.parse_args()
    files = gen.outputs(args.build, 60)
    stale = [str(p) for p, t in files.items() if not p.is_file() or p.read_text(encoding="utf-8") != t]
    require(not stale, "generated Lean files are stale: " + ", ".join(stale))
    model = lean_image()
    obj, layout = check_object(args.build, model)
    image = check_tiling(model)
    sha_image, code_end = sha_model()
    bases = check_linked(args.build, model, image, sha_image)
    check_sha_object(args.build, sha_image, code_end)
    resolved = check_relocations(args.build, layout, model)
    check_calls(args.build, model)
    check_zero_table(model)
    alignment, zero = check_alignment(obj, model)
    if args.lld:
        check_lld(args.build, args.lld, image, sha_image, model)
    print(json.dumps({
        "target": "linux-riscv64",
        "functions": len(FUNCTIONS),
        "instructions": sum(len(listing(d)) for n, _, d in model["routines"] if n in FUNCTIONS),
        "image_bytes": len(image),
        "sha_offset": model["sha_offset"],
        "resolved_relocations": resolved,
        "call_sites": len(model["calls"]),
        "runner_base": hex(bases["runner"]),
        "bench_base": hex(bases["bench"]),
        "fresh_link": bool(args.lld),
        "text_alignment": alignment,
        "zero_table_offset": zero,
        "object_sha256": hashlib.sha256(obj).hexdigest(),
        "image_sha256": hashlib.sha256(image).hexdigest(),
    }, indent=2))


if __name__ == "__main__":
    main()
