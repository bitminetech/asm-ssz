"""Alignment of the text section of an ELF64, COFF or Mach-O 64-bit object.

The proofs of ssz_hash_tree_root and ssz_build_proof assume that the image is
loaded at a multiple of 8, so that the zero root table in the code is read at a
multiple of 8. A linker places a section at a multiple of its alignment, so the
artifact checks require the text section that holds the image to have an
alignment of at least 8 (`check`).
"""
import struct

MINIMUM = 8


def text_alignment(data):
    """The alignment in bytes of the one text section (.text or __text) of an object."""
    if data[:4] == b"\x7fELF":
        shoff, = struct.unpack_from("<Q", data, 40)
        shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 58)
        headers = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shentsize) for i in range(shnum)]
        names = headers[shstrndx][4]
        found = [h[8] for h in headers if data[names + h[0]:data.index(b"\0", names + h[0])] == b".text"]
    elif data[:4] == b"\xcf\xfa\xed\xfe":
        ncmds, = struct.unpack_from("<I", data, 16)
        offset, found = 32, []
        for _ in range(ncmds):
            cmd, size = struct.unpack_from("<II", data, offset)
            if cmd == 0x19:
                nsects, = struct.unpack_from("<I", data, offset + 64)
                for j in range(nsects):
                    base = offset + 72 + 80 * j
                    if data[base:base + 16].rstrip(b"\0") == b"__text":
                        found.append(1 << struct.unpack_from("<I", data, base + 52)[0])
            offset += size
    else:
        _, count, _, _, _, optional, _ = struct.unpack_from("<HHIIIHH", data, 0)
        found = []
        for i in range(count):
            base = 20 + optional + 40 * i
            if data[base:base + 8].rstrip(b"\0") == b".text":
                code = (struct.unpack_from("<I", data, base + 36)[0] >> 20) & 0xf
                # IMAGE_SCN_ALIGN_<n>BYTES is log2(n) + 1; 0 gives no alignment.
                found.append(1 << (code - 1) if code else 0)
    if len(found) != 1:
        raise ValueError("expected one text section, found %d" % len(found))
    return found[0]


def check(data, zero_offset, label):
    """Raise ValueError unless the text section alignment is at least 8 and the
    zero root table offset in the image is a multiple of 8. Returns the alignment."""
    alignment = text_alignment(data)
    if alignment < MINIMUM:
        raise ValueError("%s: text section alignment %d is below %d" % (label, alignment, MINIMUM))
    if zero_offset % MINIMUM:
        raise ValueError("%s: zero root table offset 0x%x is not a multiple of %d" % (label, zero_offset, MINIMUM))
    return alignment
