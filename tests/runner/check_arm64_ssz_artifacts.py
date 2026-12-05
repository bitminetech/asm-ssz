#!/usr/bin/env python3
"""Check the ARM64 asm-ssz objects, archives and linked runners against the Lean image.

The Lean image lean/Models/SszModels/ARM64/Image.lean holds the .text section of
build/linux-arm64/ssz.o as 32-bit words, the symbol table of its functions and its
relocations. This script makes that file (--render) and checks, for Linux, Windows
and macOS:

- ssz.o has exactly the recorded .text bytes, functions, exports and relocations.
- libasm-ssz.a holds exactly that ssz.o and nothing else.
- sha256.o (the linked crypto_sha256) has the .text bytes of the asm-crypto Lean
  image Crypto.ARM64.imageWords that the crypto_sha256 proof uses.
- The linked runner holds the recorded ssz text once, the crypto_sha256 image once,
  and every recorded relocation resolves to a BL whose target is that image.
- The text section of ssz.o has alignment at least 8 and the zero root table offset
  is a multiple of 8, so a linked image puts the table at a multiple of 8, as the
  proofs of ssz_hash_tree_root and ssz_build_proof assume.

The macOS runner is linked by the macos CI job (tests/runner/macos.sh), which
uploads it for this check.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import text_alignment  # noqa: E402


IMAGE = "lean/Models/SszModels/ARM64/Image.lean"
SHA_IMAGE = ".lake/packages/asm-crypto/lean/Models/ARM64SHA256Image.lean"
SHA_BYTES = 896
TARGETS = ("linux-arm64", "windows-arm64", "macos-arm64")
RUNNERS = {"linux-arm64": "runner", "windows-arm64": "runner.exe", "macos-arm64": "runner"}
EXTERNAL = "crypto_sha256"
BL_OPCODE = 0x94000000

# Exported (L2) functions. Every other function is local (L0).
EXPORTS = {"ssz_serialize", "ssz_serialize_size", "ssz_deserialize", "ssz_deserialize_size",
           "ssz_hash_tree_root", "ssz_get_generalized_index", "ssz_build_proof",
           "ssz_verify_merkle_proof"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def chunk(data, start, length):
    require(0 <= start <= len(data) and 0 <= length <= len(data) - start, "out-of-file range")
    return data[start:start + length]


def unpack(fmt, data, offset):
    return struct.unpack(fmt, chunk(data, offset, struct.calcsize(fmt)))


def cstring(data, offset):
    require(0 <= offset < len(data), "invalid string offset")
    end = data.find(b"\0", offset)
    require(end >= 0, "unterminated string")
    return data[offset:end].decode("ascii")


# ---------------------------------------------------------------- Objects

def elf_object(data):
    """Return (text, symbols, relocations) of an AArch64 ELF relocatable object.

    symbols: {name: (offset, size, exported)} for function symbols in .text.
    relocations: [(offset, kind, target)] in .text.
    """
    require(data[:7] == b"\x7fELF\x02\x01\x01", "expected little-endian ELF64")
    require(unpack("<HH", data, 16) == (1, 183), "expected AArch64 relocatable ELF")
    table, = unpack("<Q", data, 40)
    stride, count, names_index = unpack("<HHH", data, 58)
    require(stride == 64 and 0 < names_index < count, "invalid ELF section table")
    sections = [unpack("<IIQQQQIIQQ", data, table + i * stride) for i in range(count)]
    names = chunk(data, sections[names_index][4], sections[names_index][5])
    by_name = {}
    for i, section in enumerate(sections):
        name = cstring(names, section[0])
        require(name not in by_name, "duplicate ELF section")
        by_name[name] = (i, section)
    require(set(by_name) - {".rela.text"} == {"", ".strtab", ".text", ".note.GNU-stack", ".eh_frame",
                                               ".rela.eh_frame", ".symtab"}, "unexpected ELF sections")
    text_index, text = by_name[".text"]
    require(text[1:4] == (1, 6, 0) and text[8] >= 16, "unexpected ELF text type/flags/alignment")
    sym_index, symtab = by_name[".symtab"]
    strings = sections[symtab[6]]
    strings = chunk(data, strings[4], strings[5])
    raw, symbols = [], {}
    for offset in range(symtab[4], symtab[4] + symtab[5], 24):
        name, info, other, section, value, size = unpack("<IBBHQQ", data, offset)
        name = cstring(strings, name)
        raw.append((name, info, section, value))
        require(info >> 4 in (0, 1), "ELF weak/unsupported symbol binding")
        if info & 15 == 2:
            require(section == text_index and other == 0, "ELF function outside .text")
            symbols[name] = (value, size, info >> 4 == 1)
        elif info >> 4 == 1:
            require(name == EXTERNAL and section == 0, "unexpected ELF global symbol")
    relocations = []
    if ".rela.text" not in by_name:
        return chunk(data, text[4], text[5]), symbols, relocations
    _, rela = by_name[".rela.text"]
    require(rela[6] == sym_index and rela[7] == text_index and rela[9] == 24, "invalid ELF .rela.text")
    for offset in range(rela[4], rela[4] + rela[5], 24):
        address, info, addend = unpack("<QQq", data, offset)
        require(info & 0xffffffff == 283 and addend == 0, "only R_AARCH64_CALL26 with addend 0")
        relocations.append((address, "call26", raw[info >> 32][0]))
    return chunk(data, text[4], text[5]), symbols, relocations


def macho_object(data):
    magic, cpu, subtype, kind, ncommands, command_bytes, _, _ = unpack("<8I", data, 0)
    require((magic, cpu, subtype, kind) == (0xfeedfacf, 0x100000c, 0, 1), "expected ARM64 Mach-O object")
    offset, section_index = 32, 0
    sections, symbols_raw = {}, []
    for _ in range(ncommands):
        cmd, length = unpack("<II", data, offset)
        if cmd == 0x19:
            nsections, = unpack("<I", data, offset + 64)
            for j in range(nsections):
                section = unpack("<16s16sQQ8I", data, offset + 72 + j * 80)
                section_index += 1
                sections[section[0].rstrip(b"\0")] = (section_index, section)
        elif cmd == 2:
            symbol_offset, nsymbols, string_offset, string_bytes = unpack("<4I", data, offset + 8)
            strings = chunk(data, string_offset, string_bytes)
            for i in range(nsymbols):
                name, kind_bits, section, desc, value = unpack("<IBBHQ", data, symbol_offset + 16 * i)
                symbols_raw.append((cstring(strings, name), kind_bits, section, value))
        offset += length
    text_index, text = sections[b"__text"]
    require(text[1].rstrip(b"\0") == b"__TEXT" and text[2] == 0 and text[5] >= 4,
            "Mach-O text address/alignment")
    code = chunk(data, text[4], text[3])
    # Function symbols: named, defined in __text. Labels such as ltmp0 are skipped.
    starts = sorted((value, name, kind_bits & 1 == 1) for name, kind_bits, section, value in symbols_raw
                    if section == text_index and kind_bits & 0x0e == 0x0e and name.lstrip("_").startswith("ssz_"))
    symbols = {}
    for i, (value, name, exported) in enumerate(starts):
        symbols[name.lstrip("_") if exported else name] = (value, None, exported)
    relocations = []
    for i in range(text[7]):
        address, info = unpack("<iI", data, text[6] + 8 * i)
        symbolnum, pcrel, length, extern, rtype = info & 0xffffff, (info >> 24) & 1, (info >> 25) & 3, (info >> 27) & 1, info >> 28
        require(rtype == 2 and pcrel == 1 and length == 2 and extern == 1, "only ARM64_RELOC_BRANCH26")
        relocations.append((address, "call26", symbols_raw[symbolnum][0].lstrip("_")))
    return code, symbols, sorted(relocations)


def coff_object(data):
    machine, count, _, symbols_at, nsymbols, optional_bytes, _ = unpack("<HHIIIHH", data, 0)
    require(machine == 0xaa64 and optional_bytes == 0, "expected ARM64 COFF object")
    sections = {}
    for i in range(count):
        section = unpack("<8s6I2HI", data, 20 + 40 * i)
        sections[section[0].rstrip(b"\0")] = (i + 1, section)
    text_index, text = sections[b".text"]
    require(text[1] == text[2] == 0, "COFF text address")
    strings_at = symbols_at + 18 * nsymbols
    string_size, = unpack("<I", data, strings_at)
    strings = chunk(data, strings_at, string_size)
    table, symbols, i = {}, {}, 0
    while i < nsymbols:
        name, value, section, kind, storage, aux = unpack("<8sIhHBB", data, symbols_at + 18 * i)
        if name[:4] == b"\0" * 4:
            name = cstring(strings, struct.unpack("<I", name[4:])[0])
        else:
            name = name.rstrip(b"\0").decode("ascii")
        table[i] = name
        if section == text_index and kind == 0x20 and name.startswith("ssz_"):
            symbols[name] = (value, None, storage == 2)
        i += 1 + aux
    relocations = []
    for j in range(text[7]):
        address, target, rtype = unpack("<IIH", data, text[5] + 10 * j)
        require(rtype == 3, "only IMAGE_REL_ARM64_BRANCH26")
        relocations.append((address, "call26", table[target]))
    return chunk(data, text[4], text[3]), symbols, sorted(relocations)


def resolve_local(text, symbols, relocations):
    """Apply branch relocations whose target is a function of the same object.

    The COFF assembler leaves local BL targets to the linker; ELF and Mach-O resolve
    them at assembly time. The addend is the immediate already in the instruction.
    """
    code = bytearray(text)
    external = []
    for offset, kind, target in relocations:
        if target not in symbols:
            external.append((offset, kind, target))
            continue
        word, = struct.unpack("<I", code[offset:offset + 4])
        require(word & 0xfc000000 == BL_OPCODE, "local relocation is not a BL")
        imm = word & 0x3ffffff
        addend = (imm - (1 << 26) if imm & (1 << 25) else imm) * 4
        displacement = symbols[target][0] + addend - offset
        require(displacement % 4 == 0 and -(1 << 27) <= displacement < (1 << 27), "local BL range")
        code[offset:offset + 4] = struct.pack("<I", BL_OPCODE | ((displacement >> 2) & 0x3ffffff))
    return bytes(code), external


def object_parts(data):
    if data.startswith(b"\x7fELF"):
        return elf_object(data)
    if data.startswith(b"\xcf\xfa\xed\xfe"):
        return macho_object(data)
    return coff_object(data)


def archive_members(data):
    require(data.startswith(b"!<arch>\n"), "expected static archive")
    offset, members = 8, {}
    while offset < len(data):
        header = chunk(data, offset, 60)
        require(header[58:] == b"`\n", "invalid archive header")
        size = int(header[48:58])
        member = chunk(data, offset + 60, size)
        name = header[:16].decode("ascii").strip()
        if name.startswith("#1/"):
            name_bytes = int(name[3:])
            name = chunk(member, 0, name_bytes).rstrip(b"\0").decode("ascii")
            member = member[name_bytes:]
        if name not in ("/", "//", "/SYM64/", "__.SYMDEF", "__.SYMDEF SORTED"):
            name = name.rstrip("/")
            require(name not in members, "duplicate archive member")
            members[name] = member
        offset += 60 + size + size % 2
    return members


# ---------------------------------------------------------------- Linked runners

def linked_sections(data, isa="arm64"):
    """Return [(address, bytes)] of the executable file-backed sections of a runner."""
    elf_machine, macho_cpu, pe_machine = {
        "arm64": (183, 0x0100000c, 0xaa64),
        "x86_64": (62, 0x01000007, 0x8664),
    }[isa]
    if data.startswith(b"\x7fELF"):
        require(unpack("<HH", data, 16) == (2, elf_machine), "expected static " + isa + " ELF executable")
        _, table = unpack("<QQ", data, 24)
        stride, count = unpack("<HH", data, 54)
        out = []
        for i in range(count):
            kind, flags, offset, address, _, file_size, size, _ = unpack("<II6Q", data, table + stride * i)
            require(kind not in (2, 3), "runner must be statically linked")
            if kind == 1 and flags & 1:
                out.append((address, chunk(data, offset, file_size)))
        return out
    if data.startswith(b"\xcf\xfa\xed\xfe"):
        _, cpu, _, kind, count, command_bytes, _, _ = unpack("<8I", data, 0)
        require(kind == 2 and cpu == macho_cpu, "expected " + isa + " Mach-O executable")
        cursor, out = 32, []
        for _ in range(count):
            command, size = unpack("<II", data, cursor)
            if command == 0x19:
                _, address, length, offset, file_size, max_prot, init_prot, _, _ = unpack("<16s4QiiII", data, cursor + 8)
                if init_prot & 4:
                    out.append((address, chunk(data, offset, file_size)))
            cursor += size
        return out
    header, = unpack("<I", data, 0x3c)
    require(data[:2] == b"MZ" and chunk(data, header, 4) == b"PE\0\0", "expected PE executable")
    machine, count, _, _, _, opt_size, _ = unpack("<HHIIIHH", data, header + 4)
    require(machine == pe_machine, "expected " + isa + " PE")
    opt = header + 24
    base, = unpack("<Q", data, opt + 24)
    out = []
    for i in range(count):
        _, size, address, file_size, offset, _, _, _, _, props = unpack("<8s6I2HI", data, opt + opt_size + 40 * i)
        if props & 0x20000000:
            out.append((base + address, chunk(data, offset, min(size, file_size))))
    return out


def find_unique(sections, pattern, mask_words, label):
    """Find the one address where pattern occurs, ignoring the masked words."""
    hits = []
    probe = pattern[:mask_words[0]] if mask_words else pattern
    spans = []
    start = 0
    for offset in mask_words:
        require(start <= offset <= len(pattern) - 4, label + ": invalid relocation field")
        spans.append((start, offset))
        start = offset + 4
    spans.append((start, len(pattern)))
    for address, blob in sections:
        start = blob.find(probe)
        while start >= 0:
            candidate = blob[start:start + len(pattern)]
            if len(candidate) == len(pattern) and all(candidate[i:j] == pattern[i:j] for i, j in spans):
                hits.append((address + start, candidate))
            start = blob.find(probe, start + 1)
    require(len(hits) == 1, label + ": expected exactly one copy in the runner")
    return hits[0]


def check_linked(data, text, relocations, sha_image):
    sections = linked_sections(data)
    masked = [offset for offset, _, _ in relocations]
    ssz_address, linked = find_unique(sections, text, masked, "ssz text")
    sha_address, _ = find_unique(sections, sha_image, [], "crypto_sha256 image")
    require(ssz_address % 16 == 0 and sha_address % 16 == 0, "linked code alignment")
    for offset, _, target in relocations:
        require(target == EXTERNAL, "unexpected relocation target")
        word, = struct.unpack("<I", linked[offset:offset + 4])
        require(word & 0xfc000000 == BL_OPCODE, "linked relocation is not a BL")
        imm = word & 0x3ffffff
        displacement = (imm - (1 << 26) if imm & (1 << 25) else imm) * 4
        require(ssz_address + offset + displacement == sha_address, "linked BL does not reach crypto_sha256")
    return ssz_address, sha_address


# ---------------------------------------------------------------- Lean image

def function_table(symbols, text_bytes, code_bytes):
    """Order functions by offset; compute sizes from the next start where needed."""
    starts = sorted((value, name, exported) for name, (value, _, exported) in symbols.items())
    out = []
    for i, (value, name, exported) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else code_bytes
        out.append((name, value, end - value, exported))
    return out


def trimmed_sizes(text, table):
    """Function size without the trailing alignment NOPs after its last instruction."""
    out = []
    for name, offset, span, exported in table:
        size = span
        while size > 0 and text[offset + size - 4:offset + size] == b"\x1f\x20\x03\xd5":
            size -= 4
        out.append((name, offset, size, exported))
    return out


def code_end(text):
    """The zero hash table follows the last function; it starts with 32 zero bytes."""
    end = text.rfind(b"\xc0\x03\x5f\xd6")  # last RET
    require(end >= 0, "no RET in text")
    end += 4
    while end % 8:
        end += 4
    return end


def render(text, symbols, relocations):
    require(len(text) % 4 == 0, "text length")
    end = code_end(text)
    table = trimmed_sizes(text, function_table(symbols, len(text), end))
    words = struct.unpack("<%dI" % (len(text) // 4), text)
    lines = ["import Init.Data.BitVec.Basic", "",
             "/-! The .text section of build/linux-arm64/ssz.o: every asm-ssz function, the",
             "alignment padding and the zero hash table. Relocation fields hold the object's",
             "unrelocated values. Generated by tests/runner/check_arm64_ssz_artifacts.py --render;",
             "the same script checks it against the Linux, Windows and macOS builds. -/", "",
             "namespace Ssz.ARM64", "",
             "/-- One function: symbol, offset in .text, bytes up to its last instruction,",
             "and whether the library exports it. -/",
             "structure FunctionEntry where",
             "  name : String",
             "  offset : Nat",
             "  bytes : Nat",
             "  exported : Bool",
             "  deriving DecidableEq, Repr", "",
             "/-- A 26-bit branch relocation (R_AARCH64_CALL26, ARM64_RELOC_BRANCH26,",
             "IMAGE_REL_ARM64_BRANCH26) at an offset in .text. -/",
             "structure Relocation where",
             "  offset : Nat",
             "  target : String",
             "  deriving DecidableEq, Repr", "",
             "set_option maxRecDepth 100000 in",
             "def textWords : Array (BitVec 32) := #["]
    for i in range(0, len(words), 4):
        lines.append("  " + ", ".join(f"0x{word:08x}#32" for word in words[i:i + 4])
                     + ("," if i + 4 < len(words) else ""))
    lines.append("]")
    lines.append("")
    lines.append(f"def textBytes : Nat := {len(text)}")
    lines.append(f"def zeroHashesOffset : Nat := {end}")
    lines.append(f"def zeroHashesBytes : Nat := {len(text) - end}")
    lines.append("")
    lines.append("def functions : List FunctionEntry := [")
    for i, (name, offset, size, exported) in enumerate(table):
        lines.append(f"  ⟨\"{name}\", {offset}, {size}, {'true' if exported else 'false'}⟩"
                     + ("," if i + 1 < len(table) else ""))
    lines.append("]")
    lines.append("")
    lines.append("def relocations : List Relocation := [")
    for i, (offset, _, target) in enumerate(relocations):
        lines.append(f"  ⟨{offset}, \"{target}\"⟩" + ("," if i + 1 < len(relocations) else ""))
    lines.append("]")
    lines.extend(["", "end Ssz.ARM64", ""])
    return "\n".join(lines)


def parse_lean(source):
    words = re.findall(r"0x([0-9a-f]{8})#32", source)
    text = b"".join(int(word, 16).to_bytes(4, "little") for word in words)
    table = [(m[0], int(m[1]), int(m[2]), m[3] == "true") for m in
             re.findall(r"⟨\"(\w+)\", (\d+), (\d+), (true|false)⟩", source)]
    relocations = [(int(m[0]), "call26", m[1]) for m in re.findall(r"⟨(\d+), \"(\w+)\"⟩", source)]
    return text, table, relocations


def model(root):
    source = (root / IMAGE).read_text()
    text, table, relocations = parse_lean(source)
    symbols = {name: (offset, size, exported) for name, offset, size, exported in table}
    require(source == render(text, symbols, relocations), "Lean image is not in generated form")
    return text, table, relocations


def zero_offset(root):
    return int(re.search(r"^def zeroHashesOffset : Nat := (\d+)$", (root / IMAGE).read_text(), re.M)[1])


def sha_model(root):
    source = (root / SHA_IMAGE).read_text()
    words = re.findall(r"0x([0-9a-f]{8})#32", source)
    image = b"".join(int(word, 16).to_bytes(4, "little") for word in words)
    require(len(image) == SHA_BYTES, "asm-crypto ARM64 SHA-256 image length")
    return image


def calls_from(text, table, relocations):
    """The call graph that the BL instructions of the image give."""
    local = {offset: name for name, offset, _, _ in table}
    external = {offset: target for offset, _, target in relocations}
    edges = set()
    for name, offset, size, _ in table:
        for site in range(offset, offset + size, 4):
            word, = struct.unpack("<I", text[site:site + 4])
            if word & 0xfc000000 != BL_OPCODE:
                continue
            if site in external:
                edges.add((name, external[site]))
                continue
            imm = word & 0x3ffffff
            target = site + (imm - (1 << 26) if imm & (1 << 25) else imm) * 4
            require(target in local, "BL to a non-function address")
            edges.add((name, local[target]))
    return edges


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(root):
    text, table, relocations = model(root)
    sha_image = sha_model(root)
    zero = zero_offset(root)
    build = root / "build"
    recorded = {name: (offset, exported) for name, offset, _, exported in table}
    require({name for name, (_, e) in recorded.items() if e} == EXPORTS, "unexpected exported set")
    graph = {tuple(line.split()) for line in (build / "linux-arm64" / "calls.txt").read_text().splitlines() if line}
    require(calls_from(text, table, relocations) == graph, "call graph differs from calls.txt")
    reports = []
    for target in TARGETS:
        directory = build / target
        obj = (directory / "ssz.o").read_bytes()
        members = archive_members((directory / "libasm-ssz.a").read_bytes())
        require(set(members) == {"ssz.o"} and members["ssz.o"] == obj, target + ": archive differs from ssz.o")
        actual, symbols, relocs = object_parts(obj)
        alignment = text_alignment.check(obj, zero, target)
        actual, relocs = resolve_local(actual, symbols, relocs)
        require(actual == text, target + ": ssz.o text differs from the Lean image")
        require({name: (offset, exported) for name, (offset, _, exported) in symbols.items()} == recorded,
                target + ": ssz.o functions differ from the Lean image")
        if target == "linux-arm64":
            for name, offset, size, _ in table:
                require(symbols[name][1] >= size, target + ": ELF symbol size below the Lean size")
        require(relocs == relocations, target + ": ssz.o relocations differ from the Lean image")
        sha_text, _, sha_relocs = object_parts((directory / "sha256.o").read_bytes())
        require(sha_text == sha_image and sha_relocs == [], target + ": sha256.o differs from asm-crypto's Lean image")
        require((directory / RUNNERS[target]).is_file(), target + ": no linked runner " + RUNNERS[target]
                + (" (the macos CI job links and uploads it)" if target.startswith("macos") else ""))
        runner = (directory / RUNNERS[target]).read_bytes()
        ssz_address, sha_address = check_linked(runner, text, relocations, sha_image)
        reports.append({"target": target, "object_sha256": digest(obj), "text_sha256": digest(actual),
                        "text_bytes": len(actual), "functions": len(table), "external_relocations": len(relocs),
                        "text_alignment": alignment, "zero_table_offset": zero,
                        "sha256_object_text_sha256": digest(sha_text),
                        "runner_sha256": digest(runner), "runner_ssz_address": hex(ssz_address),
                        "runner_crypto_sha256_address": hex(sha_address)})
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--render", action="store_true", help="print the Lean image from build/linux-arm64/ssz.o")
    args = parser.parse_args()
    if args.render:
        text, symbols, relocations = elf_object((args.root / "build" / "linux-arm64" / "ssz.o").read_bytes())
        print(render(text, symbols, relocations), end="")
        return
    print(json.dumps({"claim": "ARM64 asm-ssz object, archive and linked runner identity",
                      "trust": "Python object, archive and load-map parsers; pinned assembler and linker",
                      "artifacts": check(args.root)}, indent=2))


if __name__ == "__main__":
    main()
