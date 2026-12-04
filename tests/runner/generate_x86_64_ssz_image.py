#!/usr/bin/env python3
"""Write lean/Models/SszModels/X86_64/Image.lean from build/linux-x86_64/ssz.o.

The Lean file holds the exact .text bytes of the Linux object: one routine per
function symbol, the alignment bytes between them, and the zero hash table.
It also names the 32-bit fields that the linker fills with the address of
crypto_sha256. The object readers here are shared with
check_x86_64_ssz_artifacts.py, which reads the Windows and macOS objects too.
"""
import argparse
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]
IMAGE = ROOT / "lean/Models/SszModels/X86_64/Image.lean"
COVERAGE = ROOT / "lean/Models/SszModels/X86_64/Coverage"

# The functions of include/ssz.inc, in text order. Lean names drop the prefix.
FUNCTIONS = [
    "ssz_hash_pair", "ssz_value_level", "ssz_child_level", "ssz_level_leaf",
    "ssz_level_root", "ssz_subtree_root", "ssz_progressive_root",
    "ssz_active_fields_word", "ssz_hash_tree_root",
    "ssz_get_generalized_index", "ssz_build_proof", "ssz_verify_merkle_proof",
    "ssz_encode_value", "ssz_serialize_size", "ssz_serialize", "ssz_decode_value",
    "ssz_deserialize_size", "ssz_deserialize",
]
EXTERN = "crypto_sha256"
ZERO_LABEL_FUNCTION = "ssz_deserialize"   # the zero table follows it
ZERO_TABLE_BYTES = 65 * 32


def fail(message):
    raise SystemExit("x86-64 ssz image: " + message)


def require(condition, message):
    if not condition:
        fail(message)


class TextObject:
    """The .text bytes, symbol offsets and relocations of one object."""

    def __init__(self, text, defined, relocations):
        self.text = text                # bytes
        self.defined = defined          # name -> offset, every named text symbol
        self.symbols = {k: v for k, v in defined.items() if k.startswith("ssz_")}
        # (field offset, extern name, A relative to P) or (field offset, None, final field value)
        self.relocations = relocations


def cstring(data, offset):
    end = data.index(b"\0", offset)
    return data[offset:end].decode("ascii")


# ---------------------------------------------------------------- ELF64

def read_elf(data):
    require(data[:4] == b"\x7fELF" and data[4] == 2 and data[5] == 1, "not an ELF64 little endian object")
    require(struct.unpack_from("<H", data, 18)[0] == 62, "ELF machine is not x86-64")
    shoff = struct.unpack_from("<Q", data, 40)[0]
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 58)
    sections = []
    for i in range(shnum):
        name, kind, flags, addr, off, size, link, info, align, entsize = \
            struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shentsize)
        sections.append(dict(name=name, kind=kind, off=off, size=size, link=link, info=info, entsize=entsize))
    names = sections[shstrndx]
    for s in sections:
        s["name"] = cstring(data, names["off"] + s["name"])
    texts = [i for i, s in enumerate(sections) if s["name"] == ".text"]
    require(len(texts) == 1, "ELF object must have one .text")
    ti = texts[0]
    text = data[sections[ti]["off"]:sections[ti]["off"] + sections[ti]["size"]]
    symtab = [s for s in sections if s["kind"] == 2]
    require(len(symtab) == 1, "ELF object must have one symbol table")
    symtab = symtab[0]
    strtab = sections[symtab["link"]]
    symbols, names_by_index = {}, []
    for i in range(symtab["size"] // 24):
        name, info, other, shndx, value, size = struct.unpack_from("<IBBHQQ", data, symtab["off"] + 24 * i)
        sname = cstring(data, strtab["off"] + name)
        names_by_index.append((sname, shndx, value, info & 0xf))
        if shndx == ti and sname and (info & 0xf) in (0, 2):
            require(sname not in symbols, "duplicate symbol " + sname)
            symbols[sname] = (value, size)
    relocations = []
    for s in sections:
        if s["kind"] == 4 and s["info"] == ti:
            for i in range(s["size"] // 24):
                off, info, addend = struct.unpack_from("<QQq", data, s["off"] + 24 * i)
                kind, index = info & 0xffffffff, info >> 32
                sname, shndx, value, stype = names_by_index[index]
                # R_X86_64_PC32 (2) and PLT32 (4): S + A - P, 32 bits.
                require(kind in (2, 4), "unexpected ELF relocation type %d" % kind)
                if shndx == 0:
                    relocations.append((off, sname, addend))
                else:
                    require(shndx == ti, "relocation to another section")
                    relocations.append((off, None, value + addend - off))
        require(not (s["kind"] == 9 and s["info"] == ti), "unexpected REL section")
    return TextObject(text, {k: v[0] for k, v in symbols.items()}, relocations), \
        {k: v[1] for k, v in symbols.items()}


# ---------------------------------------------------------------- COFF

def read_coff(data):
    machine, nsections, _, symptr, nsyms, optsize, _ = struct.unpack_from("<HHIIIHH", data, 0)
    require(machine == 0x8664, "COFF machine is not x86-64")
    strings = symptr + 18 * nsyms

    def name_of(raw):
        if raw[:4] == b"\0\0\0\0":
            return cstring(data, strings + struct.unpack_from("<I", raw, 4)[0])
        return raw.rstrip(b"\0").decode("ascii")

    sections = []
    for i in range(nsections):
        base = 20 + optsize + 40 * i
        raw = data[base:base + 8]
        name = cstring(data, strings + int(raw[1:].rstrip(b"\0"))) if raw[:1] == b"/" else raw.rstrip(b"\0").decode("ascii")
        size, ptr, relptr, _, nrel, _, _ = struct.unpack_from("<IIIIHHI", data, base + 16)
        sections.append(dict(name=name, size=size, ptr=ptr, relptr=relptr, nrel=nrel))
    texts = [i for i, s in enumerate(sections) if s["name"] == ".text"]
    require(len(texts) == 1, "COFF object must have one .text")
    ti = texts[0]
    sec = sections[ti]
    text = data[sec["ptr"]:sec["ptr"] + sec["size"]]
    table, symbols, i = [], {}, 0
    while i < nsyms:
        base = symptr + 18 * i
        name = name_of(data[base:base + 8])
        value, number, _, klass, aux = struct.unpack_from("<IhHBB", data, base + 8)
        table.append((name, value, number, klass))
        for _ in range(aux):
            table.append(None)
        if number == ti + 1 and klass in (2, 3) and not name.startswith("."):
            require(name not in symbols, "duplicate symbol " + name)
            symbols[name] = value
        i += 1 + aux
    relocations = []
    for r in range(sec["nrel"]):
        off, index, kind = struct.unpack_from("<IIH", data, sec["relptr"] + 10 * r)
        # IMAGE_REL_AMD64_REL32 (4) to REL32_5 (9): S + A - (P + 4 + n), A in place.
        require(4 <= kind <= 9, "unexpected COFF relocation type %d" % kind)
        extra = kind - 4
        name, value, number, klass = table[index]
        addend = struct.unpack_from("<i", text, off)[0]
        if number == 0:
            relocations.append((off, name, addend - 4 - extra))
        else:
            require(number == ti + 1, "relocation to another section")
            relocations.append((off, None, value + addend - (off + 4 + extra)))
    return TextObject(text, symbols, relocations)


# ---------------------------------------------------------------- Mach-O

def read_macho(data):
    magic, cpu, _, _, ncmds, _, _, _ = struct.unpack_from("<IiiIIIII", data, 0)
    require(magic == 0xfeedfacf and cpu == 0x01000007, "not a Mach-O x86-64 object")
    offset, sections, symtab = 32, [], None
    for _ in range(ncmds):
        cmd, size = struct.unpack_from("<II", data, offset)
        if cmd == 0x19:
            nsects = struct.unpack_from("<I", data, offset + 64)[0]
            for j in range(nsects):
                b = offset + 72 + 80 * j
                sect = data[b:b + 16].rstrip(b"\0").decode("ascii")
                addr, sz, off, _, reloff, nreloc = struct.unpack_from("<QQIIII", data, b + 32)
                sections.append(dict(name=sect, addr=addr, size=sz, off=off, reloff=reloff, nreloc=nreloc))
        elif cmd == 2:
            symtab = struct.unpack_from("<IIII", data, offset + 8)
        offset += size
    texts = [i for i, s in enumerate(sections) if s["name"] == "__text"]
    require(len(texts) == 1 and symtab, "Mach-O object must have one __text and a symbol table")
    ti = texts[0]
    sec = sections[ti]
    require(sec["addr"] == 0, "Mach-O __text must start at address zero")
    text = data[sec["off"]:sec["off"] + sec["size"]]
    symoff, nsyms, stroff, _ = symtab
    table, symbols = [], {}
    for i in range(nsyms):
        strx, ntype, nsect, _, value = struct.unpack_from("<IBBHQ", data, symoff + 16 * i)
        name = cstring(data, stroff + strx)
        table.append((name, ntype, nsect, value))
        if nsect == ti + 1 and not ntype & 0xe0 and name:
            plain = name[1:] if name.startswith("_") else name
            require(plain not in symbols, "duplicate symbol " + plain)
            symbols[plain] = value
    relocations = []
    for r in range(sec["nreloc"]):
        address, packed = struct.unpack_from("<iI", data, sec["reloff"] + 8 * r)
        symbolnum, pcrel, length = packed & 0xffffff, (packed >> 24) & 1, (packed >> 25) & 3
        external, kind = (packed >> 27) & 1, packed >> 28
        # SIGNED (1), BRANCH (2), SIGNED_1/2/4 (6, 7, 8): pc relative, 32 bits.
        require(pcrel == 1 and length == 2 and kind in (1, 2, 6, 7, 8), "unexpected Mach-O relocation")
        extra = {1: 0, 2: 0, 6: 1, 7: 2, 8: 4}[kind]
        addend = struct.unpack_from("<i", text, address)[0]
        if external:
            name, ntype, nsect, value = table[symbolnum]
            if ntype & 0x0e == 0:     # undefined
                relocations.append((address, name[1:] if name.startswith("_") else name, addend - 4 - extra))
            else:
                require(nsect == ti + 1, "relocation to another section")
                # The field holds the addend; the result is S + A - (P + 4 + n).
                relocations.append((address, None, value + addend - (address + 4 + extra)))
        else:
            require(symbolnum == ti + 1, "relocation to another section")
            # The field already holds target - (P + 4 + n) for the object's addresses.
            relocations.append((address, None, addend))
    return TextObject(text, symbols, relocations)


def read_object(data):
    if data[:4] == b"\x7fELF":
        return read_elf(data)[0]
    if data[:4] == b"\xcf\xfa\xed\xfe":
        return read_macho(data)
    return read_coff(data)


def resolve(obj):
    """Fill every local PC-relative field. Extern fields become zero and are listed."""
    text = bytearray(obj.text)
    extern = []
    for off, name, value in sorted(obj.relocations):
        require(off + 4 <= len(text), "relocation outside text")
        if name is None:
            struct.pack_into("<i", text, off, value)
        else:
            require(name == EXTERN, "call to an undeclared external symbol " + name)
            # Every extern field must mean S - (P + 4): a rel32 call operand.
            require(value == -4, "unexpected addend for " + name)
            require(off >= 1 and text[off - 1] == 0xe8, "extern relocation is not a direct call")
            struct.pack_into("<i", text, off, 0)
            extern.append(off)
    return bytes(text), extern


# ---------------------------------------------------------------- Lean

def layout(obj, sizes):
    """Routines, gaps and the zero table, covering .text exactly once."""
    text, extern = resolve(obj)
    starts = sorted((obj.symbols[name], name) for name in FUNCTIONS)
    require([n for _, n in starts] == FUNCTIONS, "unexpected function order")
    require(set(obj.symbols) == set(FUNCTIONS), "unexpected text symbols")
    pieces, cursor = [], 0
    for start, name in starts:
        require(start >= cursor, "overlapping functions")
        if start > cursor:
            pieces.append(("gap", cursor, text[cursor:start]))
        size = sizes[name]
        pieces.append((name, start, text[start:start + size]))
        cursor = start + size
    zero = (cursor + 7) // 8 * 8
    if zero > cursor:
        pieces.append(("gap", cursor, text[cursor:zero]))
    require(len(text) == zero + ZERO_TABLE_BYTES, "zero table does not end the text")
    pieces.append(("zeroHashes", zero, text[zero:]))
    return text, extern, pieces


def rows(data, indent="  "):
    out = []
    for i in range(0, len(data), 16):
        out.append(indent + ", ".join("0x%02x" % b for b in data[i:i + 16]))
    return ",\n".join(out)


def lean_source(text, extern, pieces):
    lines = [
        "/-! Exact `.text` of build/linux-x86_64/ssz.o, written by",
        "tests/runner/generate_x86_64_ssz_image.py and checked against the Linux,",
        "Windows and macOS objects by tests/runner/check_x86_64_ssz_artifacts.py.",
        "Local relocations are resolved. Each field in `shaFields` holds zero here;",
        "the loaded code holds `crypto_sha256 - (field + 4)` there instead. -/",
        "namespace Ssz.X86_64",
        "",
        "/-- One function symbol: its name, its offset in `.text` and its bytes. -/",
        "structure Routine where",
        "  name : String",
        "  offset : Nat",
        "  bytes : Array UInt8",
        "",
        "def textSize : Nat := 0x%x" % len(text),
        "",
        "/-- The rel32 operands of the two `call crypto_sha256` instructions. -/",
        "def shaFields : List Nat := [%s]" % ", ".join("0x%x" % f for f in extern),
        "",
    ]
    gaps = []
    routines = []
    for kind, start, data in pieces:
        if kind == "gap":
            gaps.append((start, data))
        elif kind == "zeroHashes":
            lines += ["/-- zero_hashes[0..64]: 65 roots of 32 bytes, read by ssz_subtree_root. -/",
                      "def zeroHashesOffset : Nat := 0x%x" % start, "",
                      "def zeroHashes : Array UInt8 := #[", rows(data), "]", ""]
        else:
            short = kind[len("ssz_"):]
            routines.append(short)
            lines += ["def %s : Routine := ⟨\"%s\", 0x%x, #[" % (short, kind, start), rows(data), "]⟩", ""]
    lines += ["/-- Alignment bytes between routines. No branch reaches them. -/",
              "def gaps : List (Nat × Array UInt8) := ["]
    lines.append(",\n".join("  (0x%x, #[%s])" % (s, ", ".join("0x%02x" % b for b in d)) for s, d in gaps))
    lines += ["]", "", "def routines : List Routine :=", "  [" + ", ".join(routines) + "]", "",
              "end Ssz.X86_64", ""]
    return "\n".join(lines)


def camel(short):
    return "".join(part.capitalize() for part in short.split("_"))


CHUNK = 48   # instruction starts per kernel check


def instruction_starts(build, pieces):
    """Instruction starts of each routine from a linear sweep by objdump.
    They are only a certificate: the Lean kernel checks each start and its
    successors with the local decoder."""
    import re
    import subprocess
    out = subprocess.run(["objdump", "-d", str(build / "linux-x86_64/ssz.o")],
                         check=True, capture_output=True, text=True).stdout
    # An instruction line has a tab between its bytes and its mnemonic, in GNU
    # objdump (Linux) and LLVM objdump (macOS). GNU objdump puts the bytes of an
    # instruction longer than 7 bytes on extra lines with no mnemonic; they are
    # not instruction starts.
    addresses = [int(m.group(1), 16) for m in
                 re.finditer(r"^[ \t]*([0-9a-f]+):[ \t]*(?:[0-9a-f]{2} ?)+ *\t\S", out, re.M)]
    starts = {}
    for kind, start, data in pieces:
        if kind.startswith("ssz_"):
            starts[kind] = [a - start for a in addresses if start <= a < start + len(data)]
            require(starts[kind] and starts[kind][0] == 0, "no instruction at the start of " + kind)
    return starts


def coverage_sources(starts):
    """One decode coverage module per routine: its instruction starts and one
    small kernel check per chunk of them."""
    sources = {}
    for name in FUNCTIONS:
        short = name[len("ssz_"):]
        offsets = starts[name]
        chunks = [offsets[i:i + CHUNK] for i in range(0, len(offsets), CHUNK)]
        lines = [
            "import SszModels.X86_64.Coverage.Check",
            "",
            "/-! Decode coverage of `%s`, written by tests/runner/generate_x86_64_ssz_image.py." % name,
            "The starts come from a linear sweep; the kernel checks each one. -/",
            "namespace Ssz.X86_64.Coverage.%s" % camel(short),
            "",
        ]
        for k, chunk in enumerate(chunks):
            lines.append("def part%d : List Nat := [%s]" % (k, ", ".join("0x%x" % o for o in chunk)))
        union = "part%d" % (len(chunks) - 1)
        for k in reversed(range(len(chunks) - 1)):
            union = "part%d ++ (%s)" % (k, union) if k < len(chunks) - 2 else "part%d ++ %s" % (k, union)
        lines += ["", "def starts : List Nat := " + union, ""]
        for k in range(len(chunks)):
            lines.append("theorem part%d_ok : ∀ o ∈ part%d, siteOk %s starts o = true := by decide +kernel"
                         % (k, k, short))
        lines += ["", "theorem cert : Cert %s starts where" % short,
                  "  entry := by decide",
                  "  sites o h := by",
                  "    unfold starts at h"]
        for k in range(len(chunks) - 1):
            lines += ["    rcases List.mem_append.mp h with h | h",
                      "    · exact part%d_ok o h" % k]
        lines.append("    exact part%d_ok o h" % (len(chunks) - 1))
        lines += ["", "end Ssz.X86_64.Coverage.%s" % camel(short), ""]
        sources[COVERAGE / (camel(short) + ".lean")] = "\n".join(lines)
    return sources


def generate(build):
    data = (build / "linux-x86_64/ssz.o").read_bytes()
    obj, sizes = read_elf(data)
    text, extern, pieces = layout(obj, sizes)
    return lean_source(text, extern, pieces), coverage_sources(instruction_starts(build, pieces))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--check", action="store_true", help="compare instead of writing")
    args = parser.parse_args()
    source, coverage = generate(args.build)
    if args.check:
        require(IMAGE.read_text() == source, "Image.lean differs from the Linux object")
        for path, text in coverage.items():
            require(path.exists() and path.read_text() == text, "%s is not the generated file" % path.name)
        print("Image.lean matches build/linux-x86_64/ssz.o; coverage modules match")
    else:
        IMAGE.parent.mkdir(parents=True, exist_ok=True)
        IMAGE.write_text(source)
        print("wrote", IMAGE.relative_to(ROOT))
        COVERAGE.mkdir(parents=True, exist_ok=True)
        for path, text in coverage.items():
            path.write_text(text)
            print("wrote", path.relative_to(ROOT))
