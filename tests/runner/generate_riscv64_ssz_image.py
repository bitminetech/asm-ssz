#!/usr/bin/env python3
"""ELF readers and the RV64GC instruction listing shared by the RISC-V asm-ssz
image generator and artifact check.

Nothing here is trusted by the proofs: the generated Lean decode certificates
check every listed instruction against the pinned Sail decoder, and the
artifact check compares the generated Lean image with the built files.
"""
from pathlib import Path
import struct

# The functions of include/ssz.inc, in text order.
FUNCTIONS = [
    "ssz_hash_pair", "ssz_value_level", "ssz_child_level", "ssz_level_leaf",
    "ssz_level_root", "ssz_subtree_root", "ssz_progressive_root", "ssz_active_fields_word",
    "ssz_hash_tree_root",
    "ssz_get_generalized_index", "ssz_build_proof", "ssz_verify_merkle_proof",
    "ssz_encode_value", "ssz_serialize_size", "ssz_serialize", "ssz_decode_value",
    "ssz_deserialize_size", "ssz_deserialize",
]
EXPORTS = {"ssz_serialize", "ssz_serialize_size", "ssz_deserialize", "ssz_deserialize_size",
           "ssz_hash_tree_root", "ssz_get_generalized_index", "ssz_build_proof",
           "ssz_verify_merkle_proof"}
EXTERN = "crypto_sha256"
ZERO_TABLE_BYTES = 65 * 32
SHA_IMAGE_BYTES = 0x540

RELOCATION_TYPES = {
    16: "R_RISCV_BRANCH", 17: "R_RISCV_JAL", 18: "R_RISCV_CALL", 19: "R_RISCV_CALL_PLT",
    23: "R_RISCV_PCREL_HI20", 24: "R_RISCV_PCREL_LO12_I", 43: "R_RISCV_ALIGN",
    44: "R_RISCV_RVC_BRANCH", 45: "R_RISCV_RVC_JUMP", 51: "R_RISCV_RELAX",
}


def require(condition, message):
    if not condition:
        raise SystemExit("riscv64 ssz image: " + message)


def unpack(fmt, data, offset):
    size = struct.calcsize(fmt)
    require(0 <= offset and offset + size <= len(data), "read past the end of the file")
    return struct.unpack_from(fmt, data, offset)


def cstring(data, offset):
    end = data.find(b"\0", offset)
    require(0 <= offset < len(data) and end >= 0, "invalid string")
    return data[offset:end].decode("ascii")


class Elf:
    """A little-endian ELF64 RISC-V file: sections, symbols and program headers."""

    def __init__(self, data):
        require(data[:7] == b"\x7fELF\x02\x01\x01", "expected a little-endian ELF64 file")
        self.data = data
        self.kind, machine = unpack("<HH", data, 16)
        require(machine == 243, "expected a RISC-V ELF file")
        self.phoff, self.shoff = unpack("<QQ", data, 32)
        self.phentsize, self.phnum, self.shentsize, self.shnum, self.shstrndx = unpack(
            "<HHHHH", data, 54)
        self.sections = []
        for i in range(self.shnum):
            name, kind, flags, addr, offset, size, link, info, align, entsize = unpack(
                "<IIQQQQIIQQ", data, self.shoff + i * self.shentsize)
            self.sections.append(dict(name=name, kind=kind, flags=flags, addr=addr, offset=offset,
                                      size=size, link=link, info=info, entsize=entsize))
        names = self.sections[self.shstrndx]
        for section in self.sections:
            section["name"] = cstring(data, names["offset"] + section["name"])

    def section(self, name):
        found = [s for s in self.sections if s["name"] == name]
        require(len(found) == 1, f"expected one {name} section")
        return found[0]

    def contents(self, section):
        return self.data[section["offset"]:section["offset"] + section["size"]]

    def symbols(self):
        table = self.section(".symtab")
        strings = self.sections[table["link"]]
        result = []
        for i in range(table["size"] // 24):
            name, info, other, shndx, value, size = unpack(
                "<IBBHQQ", self.data, table["offset"] + i * 24)
            result.append(dict(name=cstring(self.data, strings["offset"] + name), bind=info >> 4,
                               type=info & 15, shndx=shndx, value=value, size=size))
        return result

    def relocations(self, name):
        table = self.section(name)
        symbols = self.symbols()
        result = []
        for i in range(table["size"] // 24):
            offset, info, addend = unpack("<QQq", self.data, table["offset"] + i * 24)
            kind = info & 0xffffffff
            require(kind in RELOCATION_TYPES, f"unexpected relocation type {kind}")
            symbol = symbols[info >> 32]["name"] if info >> 32 else ""
            result.append(dict(offset=offset, kind=RELOCATION_TYPES[kind], target=symbol,
                               addend=addend))
        return result

    def read_virtual(self, address, length):
        """Bytes at a virtual address, backed by one executable, read-only load segment."""
        found = []
        for i in range(self.phnum):
            kind, flags, offset, vaddr, _, file_size, mem_size, _ = unpack(
                "<IIQQQQQQ", self.data, self.phoff + i * self.phentsize)
            if kind == 1 and vaddr <= address < vaddr + mem_size:
                require(flags == 5, "code is not in a readable, executable, non-writable segment")
                require(address + length <= vaddr + file_size, "image exceeds the file-backed segment")
                found.append(self.data[offset + address - vaddr:offset + address - vaddr + length])
        require(len(found) == 1, "image must be backed by one load segment")
        return found[0]


def object_layout(path):
    """The .text bytes, function symbols and relocations of ssz.o."""
    elf = Elf(Path(path).read_bytes())
    require(elf.kind == 1, "ssz.o is not a relocatable object")
    text = elf.section(".text")
    index = elf.sections.index(text)
    functions = {}
    for symbol in elf.symbols():
        if symbol["type"] == 2:
            require(symbol["shndx"] == index, "function outside .text")
            require(symbol["name"] not in functions, "duplicate function symbol")
            functions[symbol["name"]] = dict(offset=symbol["value"], size=symbol["size"],
                                             exported=symbol["bind"] == 1)
    require(list(functions) and sorted(functions, key=lambda f: functions[f]["offset"]) == FUNCTIONS,
            "unexpected function symbols")
    for name, function in functions.items():
        require(function["exported"] == (name in EXPORTS), f"wrong binding for {name}")
    undefined = sorted(s["name"] for s in elf.symbols() if s["shndx"] == 0 and s["name"])
    require(undefined == [EXTERN], "unexpected undefined symbols")
    return dict(text=elf.contents(text), functions=functions,
                relocations=elf.relocations(".rela.text"))


def linked_layout(path):
    """The linked asm-ssz region of an executable: from the first function to crypto_sha256,
    plus the crypto_sha256 image."""
    elf = Elf(Path(path).read_bytes())
    require(elf.kind == 2, f"{path} is not an executable")
    addresses = {}
    for symbol in elf.symbols():
        if symbol["name"] in FUNCTIONS or symbol["name"] == EXTERN:
            if symbol["type"] != 2:
                continue
            require(symbol["name"] not in addresses, f"duplicate {symbol['name']} in {path}")
            addresses[symbol["name"]] = (symbol["value"], symbol["size"])
    require(set(addresses) == set(FUNCTIONS) | {EXTERN}, f"missing functions in {path}")
    base = addresses[FUNCTIONS[0]][0]
    sha = addresses[EXTERN][0]
    require(base % 16 == 0 and sha % 16 == 0 and sha > base, "unexpected linked placement")
    functions = {name: dict(offset=addresses[name][0] - base, size=addresses[name][1])
                 for name in FUNCTIONS}
    require(sorted(functions, key=lambda f: functions[f]["offset"]) == FUNCTIONS,
            "linked functions are out of order")
    return dict(base=base, image=elf.read_virtual(base, sha - base), functions=functions,
                sha_offset=sha - base, sha_size=addresses[EXTERN][1],
                sha_image=elf.read_virtual(sha, SHA_IMAGE_BYTES))


# ---------------------------------------------------------------- Instruction listing

def bits(word, high, low):
    return (word >> low) & ((1 << (high - low + 1)) - 1)


def signed(value, width):
    return value - (1 << width) if value >> (width - 1) else value


def addr(value):
    return f"0x{value & 0xffffffffffffffff:x}"


def scalar(op, width):
    return f".base (.scalar ⟨{op}, {width}⟩)"


WIDTHS = {1: ".byte", 4: ".word", 8: ".double"}


def decode_compressed(h):
    """A 16-bit instruction as a Lean Op term, in Sail's expanded form."""
    quadrant, funct3 = h & 3, h >> 13
    rd, rs2 = bits(h, 11, 7), bits(h, 6, 2)
    rdp, rs1p = bits(h, 4, 2) + 8, bits(h, 9, 7) + 8
    imm6 = signed((bits(h, 12, 12) << 5) | bits(h, 6, 2), 6)
    if quadrant == 0:
        if funct3 == 0 and h != 0:
            imm = (bits(h, 12, 11) << 4) | (bits(h, 10, 7) << 6) | (bits(h, 6, 6) << 2) | (bits(h, 5, 5) << 3)
            require(imm != 0, "reserved C.ADDI4SPN")
            return "C.ADDI4SPN", scalar(f".addi {rdp} 2 {addr(imm)}", 2)
        uimm = (bits(h, 12, 10) << 3) | (bits(h, 6, 5) << 6)
        if funct3 == 3:
            return "C.LD", scalar(f".load .double {rdp} {rs1p} {addr(uimm)}", 2)
        if funct3 == 7:
            return "C.SD", scalar(f".store .double {rdp} {rs1p} {addr(uimm)}", 2)
    if quadrant == 1:
        if funct3 == 0:
            if rd == 0 and imm6 == 0:
                return "C.NOP", scalar(".addi 0 0 0x0", 2)
            return "C.ADDI", scalar(f".addi {rd} {rd} {addr(imm6)}", 2)
        if funct3 == 2:
            return "C.LI", scalar(f".addi {rd} 0 {addr(imm6)}", 2)
        if funct3 == 3 and rd == 2:
            imm = signed((bits(h, 12, 12) << 9) | (bits(h, 6, 6) << 4) | (bits(h, 5, 5) << 6)
                         | (bits(h, 4, 3) << 7) | (bits(h, 2, 2) << 5), 10)
            return "C.ADDI16SP", scalar(f".addi 2 2 {addr(imm)}", 2)
        if funct3 == 4:
            funct2 = bits(h, 11, 10)
            shamt = (bits(h, 12, 12) << 5) | bits(h, 6, 2)
            if funct2 == 0:
                return "C.SRLI", scalar(f".srli {rs1p} {rs1p} {shamt}", 2)
            if funct2 == 2:
                return "C.ANDI", scalar(f".andi {rs1p} {rs1p} {addr(imm6)}", 2)
            if funct2 == 3 and bits(h, 12, 12) == 0:
                kind = {1: "xor", 2: "or", 3: "and"}.get(bits(h, 6, 5))
                if kind:
                    return "C." + kind.upper(), scalar(f".{kind} {rs1p} {rs1p} {rdp}", 2)
        if funct3 == 5:
            imm = signed((bits(h, 12, 12) << 11) | (bits(h, 11, 11) << 4) | (bits(h, 10, 9) << 8)
                         | (bits(h, 8, 8) << 10) | (bits(h, 7, 7) << 6) | (bits(h, 6, 6) << 7)
                         | (bits(h, 5, 3) << 1) | (bits(h, 2, 2) << 5), 12)
            return "C.J", scalar(f".jump {addr(imm)}", 2), imm
        if funct3 in (6, 7):
            imm = signed((bits(h, 12, 12) << 8) | (bits(h, 11, 10) << 3) | (bits(h, 6, 5) << 6)
                         | (bits(h, 4, 3) << 1) | (bits(h, 2, 2) << 5), 9)
            test = ".eq" if funct3 == 6 else ".ne"
            return ("C.BEQZ" if funct3 == 6 else "C.BNEZ",
                    scalar(f".branch {test} {rs1p} 0 {addr(imm)}", 2), imm)
    if quadrant == 2:
        if funct3 == 0 and rd != 0:
            shamt = (bits(h, 12, 12) << 5) | bits(h, 6, 2)
            return "C.SLLI", scalar(f".slli {rd} {rd} {shamt}", 2)
        if funct3 == 3 and rd != 0:
            imm = (bits(h, 12, 12) << 5) | (bits(h, 6, 5) << 3) | (bits(h, 4, 2) << 6)
            return "C.LDSP", scalar(f".load .double {rd} 2 {addr(imm)}", 2)
        if funct3 == 4:
            if bits(h, 12, 12) == 0:
                if rs2 == 0 and rd == 1:
                    return "C.JR", scalar(".ret", 2)
                if rs2 != 0 and rd != 0:
                    return "C.MV", scalar(f".add {rd} 0 {rs2}", 2)
            elif rs2 != 0 and rd != 0:
                return "C.ADD", scalar(f".add {rd} {rd} {rs2}", 2)
        if funct3 == 7:
            imm = (bits(h, 12, 10) << 3) | (bits(h, 9, 7) << 6)
            return "C.SDSP", scalar(f".store .double {rs2} 2 {addr(imm)}", 2)
    require(False, f"unsupported compressed instruction {h:#06x}")


def decode_base(w):
    """A 32-bit instruction as a Lean Op term."""
    opcode, rd, funct3 = w & 0x7f, bits(w, 11, 7), bits(w, 14, 12)
    rs1, rs2, funct7 = bits(w, 19, 15), bits(w, 24, 20), bits(w, 31, 25)
    imm_i = signed(bits(w, 31, 20), 12)
    imm_s = signed((bits(w, 31, 25) << 5) | bits(w, 11, 7), 12)
    if opcode == 0x03:
        if funct3 == 4:
            return "LBU", scalar(f".load .byte {rd} {rs1} {addr(imm_i)}", 4)
        if funct3 == 2:
            return "LW", scalar(f".load .word {rd} {rs1} {addr(imm_i)}", 4)
        if funct3 == 3:
            return "LD", scalar(f".load .double {rd} {rs1} {addr(imm_i)}", 4)
        if funct3 == 6:
            return "LWU", f".lwu {rd} {rs1} {addr(imm_i)}"
    if opcode == 0x23 and funct3 in (0, 2, 3):
        width = {0: ".byte", 2: ".word", 3: ".double"}[funct3]
        name = {0: "SB", 2: "SW", 3: "SD"}[funct3]
        return name, scalar(f".store {width} {rs2} {rs1} {addr(imm_s)}", 4)
    if opcode == 0x13:
        if funct3 == 0:
            return "ADDI", scalar(f".addi {rd} {rs1} {addr(imm_i)}", 4)
        if funct3 == 7:
            return "ANDI", scalar(f".andi {rd} {rs1} {addr(imm_i)}", 4)
        if funct3 == 3:
            return "SLTIU", f".alui .sltiu {rd} {rs1} {addr(imm_i)}"
        if funct3 == 4:
            return "XORI", f".alui .xori {rd} {rs1} {addr(imm_i)}"
        if funct3 == 1 and bits(w, 31, 26) == 0:
            return "SLLI", scalar(f".slli {rd} {rs1} {bits(w, 25, 20)}", 4)
        if funct3 == 5 and bits(w, 31, 26) == 0:
            return "SRLI", scalar(f".srli {rd} {rs1} {bits(w, 25, 20)}", 4)
    if opcode == 0x33:
        if funct7 == 0:
            kind = {0: "add", 4: "xor", 6: "or", 7: "and"}.get(funct3)
            if kind:
                return kind.upper(), scalar(f".{kind} {rd} {rs1} {rs2}", 4)
            kind = {1: "sll", 3: "sltu", 5: "srl"}.get(funct3)
            if kind:
                return kind.upper(), f".alu .{kind} {rd} {rs1} {rs2}"
        if funct7 == 0x20 and funct3 == 0:
            return "SUB", f".base (.sub {rd} {rs1} {rs2})"
        if funct7 == 1:
            if funct3 == 0:
                return "MUL", f".mul false {rd} {rs1} {rs2}"
            if funct3 == 3:
                return "MULHU", f".mul true {rd} {rs1} {rs2}"
            if funct3 == 5:
                return "DIVU", f".divu {rd} {rs1} {rs2}"
            if funct3 == 7:
                return "REMU", f".remu {rd} {rs1} {rs2}"
    if opcode == 0x63:
        imm = signed((bits(w, 31, 31) << 12) | (bits(w, 7, 7) << 11) | (bits(w, 30, 25) << 5)
                     | (bits(w, 11, 8) << 1), 13)
        test = {0: ".eq", 1: ".ne", 6: ".ltu", 7: ".geu"}.get(funct3)
        if test:
            return "B" + test[1:].upper(), scalar(f".branch {test} {rs1} {rs2} {addr(imm)}", 4), imm
        if funct3 == 5:
            return "BGE", f".bge {rs1} {rs2} {addr(imm)}", imm
    if opcode == 0x6f:
        imm = signed((bits(w, 31, 31) << 20) | (bits(w, 19, 12) << 12) | (bits(w, 20, 20) << 11)
                     | (bits(w, 30, 21) << 1), 21)
        return "JAL", f".base (.jal {rd} {addr(imm)})", imm
    if opcode == 0x17:
        return "AUIPC", scalar(f".auipc {rd} {addr(signed(w >> 12, 20) << 12)}", 4)
    require(False, f"unsupported instruction {w:#010x}")


def listing(code):
    """(offset, width, word, mnemonic, Lean op, displacement or None) for each instruction."""
    offset = 0
    result = []
    while offset < len(code):
        low = code[offset]
        width = 4 if low & 3 == 3 else 2
        require(not (width == 4 and low & 31 == 31), f"long instruction at {offset:#x}")
        require(offset + width <= len(code), f"incomplete instruction at {offset:#x}")
        word = int.from_bytes(code[offset:offset + width], "little")
        decoded = decode_compressed(word) if width == 2 else decode_base(word)
        mnemonic, op = decoded[0], decoded[1]
        displacement = decoded[2] if len(decoded) > 2 else None
        result.append((offset, width, word, mnemonic, op, displacement))
        offset += width
    return result


# ---------------------------------------------------------------- Lean output

import argparse
import sys

ROOT = Path(__file__).resolve().parents[2]
MODELS = ROOT / "lean/Models"
PACKAGE = "SszModels.RISCV64"
GENERATED = "-- Generated by tests/runner/generate_riscv64_ssz_image.py. Do not edit.\n"


def module_name(function):
    return "".join(part.title() for part in function.removeprefix("ssz_").split("_"))


def byte_array(data, indent="  "):
    rows = [", ".join(f"0x{b:02x}" for b in data[i:i + 16]) for i in range(0, len(data), 16)]
    return "#[\n" + ",\n".join(indent + row for row in rows) + "\n]"


def lean_string(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def layout(build):
    directory = Path(build) / "linux-riscv64"
    obj = object_layout(directory / "ssz.o")
    linked = linked_layout(directory / "runner")
    other = linked_layout(directory / "bench")
    require(other["image"] == linked["image"] and other["functions"] == linked["functions"]
            and other["sha_offset"] == linked["sha_offset"] and other["sha_image"] == linked["sha_image"],
            "runner and bench place the asm-ssz image differently")
    return obj, linked


def regions(linked):
    """Functions, padding and the zero table tile the image from 0 to the crypto_sha256 offset.
    The linker may put padding between the zero table and crypto_sha256, to align crypto_sha256."""
    image, functions = linked["image"], linked["functions"]
    last = functions[FUNCTIONS[-1]]
    zero = (last["offset"] + last["size"] + 7) // 8 * 8
    end = zero + ZERO_TABLE_BYTES
    require(end <= linked["sha_offset"] < end + 16, "zero table does not end just before crypto_sha256")
    pieces, cursor = [], 0
    for name in FUNCTIONS:
        f = functions[name]
        if f["offset"] > cursor:
            pieces.append(("padding", cursor, image[cursor:f["offset"]]))
        require(f["offset"] >= cursor, "overlapping functions")
        pieces.append((name, f["offset"], image[f["offset"]:f["offset"] + f["size"]]))
        cursor = f["offset"] + f["size"]
    if zero > cursor:
        pieces.append(("padding", cursor, image[cursor:zero]))
    pieces.append(("zero", zero, image[zero:end]))
    if linked["sha_offset"] > end:
        pieces.append(("padding", end, image[end:linked["sha_offset"]]))
    return pieces


def call_sites(linked):
    """(caller, offset in caller, callee) for every JAL that links ra."""
    starts = {linked["functions"][n]["offset"]: n for n in FUNCTIONS}
    starts[linked["sha_offset"]] = EXTERN
    sites = []
    for name in FUNCTIONS:
        f = linked["functions"][name]
        for off, _, _, mnemonic, op, disp in listing(linked["image"][f["offset"]:f["offset"] + f["size"]]):
            if mnemonic == "JAL":
                require(op.startswith(".base (.jal 1 "), "JAL that does not link ra")
                target = f["offset"] + off + disp
                require(target in starts, f"call into the middle of a function at {name}+{off:#x}")
                sites.append((name, off, starts[target]))
    return sites


def image_module(obj, linked):
    out = [GENERATED, "import SszModels.RISCV64.SailDecode\n\n",
           "/-! The linked Linux RV64GC asm-ssz image, as the runner and bench executables hold it.\n",
           f"Offsets count from `{FUNCTIONS[0]}`. The object tables record build/linux-riscv64/ssz.o\n",
           "before linker relaxation. tests/runner/check_riscv64_ssz_artifacts.py checks both. -/\n\n",
           "namespace Ssz.RISCV64.Image\n\n",
           "structure ObjectSymbol where\n  name : String\n  offset : Nat\n  size : Nat\n  exported : Bool\n\n",
           "structure Relocation where\n  offset : Nat\n  kind : String\n  target : String\n  addend : Int\n\n"]
    out.append(f"/-- Bytes of the object's .text section. -/\ndef objectTextBytes : Nat := 0x{len(obj['text']):x}\n\n")
    out.append("def objectSymbols : List ObjectSymbol := [\n")
    out.append(",\n".join(
        f"  ⟨{lean_string(n)}, 0x{f['offset']:x}, 0x{f['size']:x}, {'true' if f['exported'] else 'false'}⟩"
        for n, f in sorted(obj["functions"].items(), key=lambda x: x[1]["offset"])))
    out.append("\n]\n\n/-- Every .rela.text entry of the object, in file order. -/\n")
    out.append("def objectRelocations : List Relocation := [\n")
    out.append(",\n".join(
        f"  ⟨0x{r['offset']:x}, {lean_string(r['kind'])}, {lean_string(r['target'])}, {r['addend']}⟩"
        for r in obj["relocations"]))
    out.append("\n]\n\n")
    out.append(f"/-- Offset of `crypto_sha256` from `{FUNCTIONS[0]}` in the linked image. -/\n"
               f"def shaOffset : Nat := 0x{linked['sha_offset']:x}\n\n")
    names = []
    for kind, offset, data in regions(linked):
        if kind == "padding":
            name = f"padding_{offset:x}"
            label = "Alignment bytes between functions; never executed"
        elif kind == "zero":
            name = "zeroTable"
            label = "The 65 zero subtree roots read through `Ctx.zero`"
        else:
            name = kind
            label = f"Function `{kind}`"
        names.append(name)
        out.append(f"/-- {label}. -/\ndef {name} : Routine := ⟨{lean_string(name if kind != 'padding' and kind != 'zero' else name)}, 0x{offset:x}, "
                   f"{byte_array(data)}⟩\n\n")
    out.append("/-- Every routine, in address order. They tile the image up to `shaOffset`. -/\n")
    out.append("def routines : List Routine := [" + ", ".join(names) + "]\n\n")
    out.append("def functions : List Routine := [" + ", ".join(FUNCTIONS) + "]\n\n")
    out.append("/-- (caller, offset of the JAL in the caller, callee) for every call. -/\n")
    out.append("def calls : List (String × Nat × String) := [\n")
    out.append(",\n".join(f"  ({lean_string(a)}, 0x{o:x}, {lean_string(b)})" for a, o, b in call_sites(linked)))
    out.append("\n]\n\nend Ssz.RISCV64.Image\n")
    return "".join(out)


def program_module(linked):
    out = [GENERATED, "import SszModels.RISCV64.Op\n\n",
           "/-! Instruction listing of each linked function: (offset in the function, instruction).\n",
           "The Sail certificates under SszModels.RISCV64.Decode prove every entry. -/\n\n",
           "namespace Ssz.RISCV64.Program\n\n"]
    for name in FUNCTIONS:
        f = linked["functions"][name]
        rows = listing(linked["image"][f["offset"]:f["offset"] + f["size"]])
        out.append(f"def {name} : List (Nat × Op) := [\n")
        out.append(",\n".join(f"  (0x{off:x}, {op})" for off, _, _, _, op, _ in rows))
        out.append("\n]\n\n")
    out.append("end Ssz.RISCV64.Program\n")
    return "".join(out)


PART_HEADER = """namespace Ssz.RISCV64.Decode
open Crypto.RISCV64.SailPort
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

"""


def part_module(name, part_id, rows):
    out = [GENERATED, "import SszModels.RISCV64.Image\nimport SszModels.RISCV64.Program\n\n", PART_HEADER]
    for off, width, word, _, op, _ in rows:
        out.append(f"private theorem c_{off:x} (s : RegisterMachine) (profile : DecodeProfile s) :\n"
                   f"    SszDecodeAt Image.{name} s 0x{off:x} ({op}) := by\n"
                   f"  ssz_decode{width * 8} (0x{word:x}#{width * 8}) in s under profile\n\n")
    out.append(f"def {name}_part{part_id} : List (Nat × Op) := [\n")
    out.append(",\n".join(f"  (0x{off:x}, {op})" for off, _, _, _, op, _ in rows))
    out.append("\n]\n\n")
    out.append(f"theorem {name}_decode{part_id} (s : RegisterMachine) (profile : DecodeProfile s) :\n"
               f"    ∀ p ∈ {name}_part{part_id}, SszDecodeAt Image.{name} s p.1 p.2 := by\n"
               f"  simp only [{name}_part{part_id}, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,\n"
               f"    implies_true, and_true]\n"
               f"  exact ⟨{', '.join(f'c_{off:x} s profile' for off, *_ in rows)}⟩\n\n")
    out.append("end Ssz.RISCV64.Decode\n")
    return "".join(out)


def function_module(name, parts):
    module = module_name(name)
    imports = "".join(f"import {PACKAGE}.Decode.{module}.Part{i}\n" for i in range(parts))
    joined = " ++ (".join(f"{name}_part{i}" for i in range(parts)) + ")" * (parts - 1)
    cases = "\n".join(f"  · exact {name}_decode{i} s profile p h" for i in range(parts))
    split = (f"  simp only [List.mem_append] at h\n  rcases h with {' | '.join('h' for _ in range(parts))}\n{cases}"
             if parts > 1 else f"  exact {name}_decode0 s profile p h")
    return f"""{GENERATED}{imports}
namespace Ssz.RISCV64.Decode
open Crypto.RISCV64.SailPort

set_option maxRecDepth 100000

theorem {name}_program : Program.{name} = {joined} := by
  decide +kernel

/-- The instruction starts of `{name}` are exactly the listed offsets. -/
theorem {name}_starts :
    instructionStarts Image.{name}.read Image.{name}.image.size 0 (Image.{name}.image.size / 2) =
      some (Program.{name}.map Prod.fst) := by
  decide +kernel

/-- Sail decodes every listed instruction of `{name}`. -/
theorem {name}_decodes (s : RegisterMachine) (profile : DecodeProfile s) :
    ∀ p ∈ Program.{name}, SszDecodeAt Image.{name} s p.1 p.2 := by
  intro p h
  rw [{name}_program] at h
{split}

end Ssz.RISCV64.Decode
"""


def decode_module():
    imports = "".join(f"import {PACKAGE}.Decode.{module_name(n)}\n" for n in FUNCTIONS)
    return f"""{GENERATED}{imports}
/-! Every function of the linked image decodes fully under the pinned Sail decoder. -/

namespace Ssz.RISCV64.Decode
open Crypto.RISCV64.SailPort

/-- A function's listed instructions are exactly its instruction starts, and
Sail decodes each one to the listed instruction. -/
def Decodes (r : Routine) (program : List (Nat × Op)) : Prop :=
  instructionStarts r.read r.image.size 0 (r.image.size / 2) = some (program.map Prod.fst) ∧
    ∀ s, DecodeProfile s → ∀ p ∈ program, SszDecodeAt r s p.1 p.2

{"".join(f'''theorem {n}_full : Decodes Image.{n} Program.{n} :=
  ⟨{n}_starts, {n}_decodes⟩

''' for n in FUNCTIONS)}end Ssz.RISCV64.Decode
"""


def listed_module(name, offset, rows):
    out = [GENERATED, "import SszProofs.RISCV64.Execution\n\n",
           f"/-! The listed instruction at every offset of `{name}`, as `localAt` finds it. -/\n\n",
           f"namespace Ssz.RISCV64.{name}.Listed\n\nopen Ssz.RISCV64\n\nset_option maxRecDepth 100000\n\n"]
    for off, _, _, _, op, _ in rows:
        out.append(f"theorem at_{off:x} : localAt 0x{offset + off:x} = some ({op}) := by decide +kernel\n")
    out.append(f"\nend Ssz.RISCV64.{name}.Listed\n")
    return "".join(out)


def outputs(build, batch):
    obj, linked = layout(build)
    base = MODELS / "SszModels/RISCV64"
    files = {base / "Image.lean": image_module(obj, linked), base / "Program.lean": program_module(linked),
             base / "Decode.lean": decode_module()}
    for name in FUNCTIONS:
        f = linked["functions"][name]
        rows = listing(linked["image"][f["offset"]:f["offset"] + f["size"]])
        parts = [rows[i:i + batch] for i in range(0, len(rows), batch)]
        for i, rows_i in enumerate(parts):
            files[base / "Decode" / module_name(name) / f"Part{i}.lean"] = part_module(name, i, rows_i)
        files[base / "Decode" / f"{module_name(name)}.lean"] = function_module(name, len(parts))
        files[ROOT / "lean/Proofs/SszProofs/RISCV64" / name / "Listed.lean"] = listed_module(name, f["offset"], rows)
    return files


def main():
    parser = argparse.ArgumentParser(description="Write the RV64 asm-ssz Lean image, listing and decode certificates.")
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--batch-size", type=int, default=60)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    options = parser.parse_args()
    files = outputs(options.build, options.batch_size)
    stale = False
    decode_dir = MODELS / "SszModels/RISCV64/Decode"
    existing = set(decode_dir.rglob("*.lean")) if decode_dir.exists() else set()
    for path in existing - set(files):
        print(f"unexpected generated file: {path}", file=sys.stderr)
        stale = True
    for path, text in files.items():
        if options.check:
            if not path.is_file() or path.read_text(encoding="utf-8") != text:
                print(f"missing or stale: {path}", file=sys.stderr)
                stale = True
        elif not path.is_file() or path.read_text(encoding="utf-8") != text:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
    return int(stale)


if __name__ == "__main__":
    sys.exit(main())
