"""Vectors for the refusal paths, with expected results from the reference implementation.

The official vectors test valid encodings, paths and proofs, and one decode
failure. These cases change valid inputs in set ways, and ssz-specs v0.1.0
decides each result: the Python spec's decode_bytes, get_generalized_index and
build_proof. The generator fails when a refusal code gets no case.
The size reject cases (SIZE_REJECTS) are written by hand, with expected results
from the Lean reference.
"""
import random
from typing import ClassVar

from ssz import (
    ACTIVE_FIELDS_KEY,
    LENGTH_KEY,
    BaseUint,
    BitList,
    BitVector,
    Boolean,
    ByteList,
    ByteVector,
    Container,
    List,
    ProgressiveBitList,
    ProgressiveContainer,
    ProgressiveList,
    Uint8,
    Uint32,
    Uint64,
    Vector,
    active_fields,
    build_proof,
    element_type,
    get_generalized_index,
)
from ssz.exceptions import SSZError
from ssz.gindex import gindex_concat, progressive_chunk_gindex
from ssz.layout import merkle_layout

SEED = 20261112
# TRAILING_BYTES is left out: decode_bytes gives deserialize the whole input as
# its scope, and every type in scope reads its whole scope or raises first.
DECODE_FAULTS = (
    "SCOPE", "SCOPE_TOO_SMALL", "SCOPE_UNDIVIDED", "TRUNCATED",
    "FIRST_OFFSET", "OFFSET_UNORDERED", "OFFSET_PAST_SCOPE", "OFFSET_UNALIGNED",
    "OFFSET_BELOW_TABLE", "EMPTY_ENCODING", "NO_DELIMITER", "TRAILING_ZEROS",
    "PADDING_BITS", "NOT_A_BIT", "LIMIT", "COUNT",
)
PATH_FAULTS = ("NO_PARTS", "NO_MIXIN", "NO_PARTS_MIXIN", "NO_SUCH_FIELD", "NO_SUCH_POSITION",
               "GINDEX_TOO_LARGE")
PROOF_FAULTS = ("NOT_A_GINDEX", "PATH_INTO_MIXIN", "PATH_INTO_PACKED", "PATH_INTO_GAP")
# Faults that only the progressive cases reach (checked on their own, so the old checks stay as they were).
PROGRESSIVE_PROOF_FAULTS = ("PATH_INTO_MIXIN", "PATH_INTO_PACKED", "PATH_INTO_GAP", "PATH_PAST_SPINE")
PROGRESSIVE_PATH_FAULTS = ("NO_PARTS", "NO_MIXIN", "NO_PARTS_MIXIN", "NO_SUCH_FIELD", "GINDEX_TOO_LARGE")
STEP_LENGTH = (1 << 64) - 1
STEP_ACTIVE_FIELDS = (1 << 64) - 2
REJECTS_PER_FAULT = 3      # decode cases kept for each type and fault
ACCEPTED_PER_TYPE = 2      # changed encodings that the spec still accepts
WALKS_PER_TYPE = 16        # random paths for each type
DESCENTS_PER_VALUE = 32    # random generalized indices for each value
PROOFS_PER_OUTCOME = 5     # proof cases kept for each value and outcome


# Small types that reach each refusal in few bytes.
class Bytes4(ByteVector):
    LENGTH = 4


class ByteList8(ByteList):
    LIMIT = 8


class Bits1(BitVector):
    LENGTH: ClassVar[int] = 1


class Bits7(BitVector):
    LENGTH: ClassVar[int] = 7


class Bits9(BitVector):
    LENGTH: ClassVar[int] = 9


class BitList8(BitList):
    LIMIT: ClassVar[int] = 8


class BitList16(BitList):
    LIMIT: ClassVar[int] = 16


class Uint32List4(List[Uint32]):
    LIMIT: ClassVar[int] = 4
    ELEMENT_TYPE = Uint32


class Bytes4List3(List[Bytes4]):
    LIMIT: ClassVar[int] = 3
    ELEMENT_TYPE = Bytes4


class Uint64Vector2(Vector[Uint64]):
    LENGTH: ClassVar[int] = 2
    ELEMENT_TYPE = Uint64


class BooleanVector3(Vector[Boolean]):
    LENGTH: ClassVar[int] = 3
    ELEMENT_TYPE = Boolean


class FixedFields(Container):
    a: Uint8
    b: Boolean
    c: Uint32
    d: Bits7


class VariableFields(Container):
    a: Uint64
    b: Uint32List4
    c: BitList8
    d: ByteList8
    e: Boolean


class ByteList8List3(List[ByteList8]):
    LIMIT: ClassVar[int] = 3
    ELEMENT_TYPE = ByteList8


class ByteList8Vector2(Vector[ByteList8]):
    LENGTH: ClassVar[int] = 2
    ELEMENT_TYPE = ByteList8


class Nested(Container):
    x: VariableFields
    y: ByteList8List3
    z: FixedFields
    w: ByteList8Vector2


class VariableFieldsList2(List[VariableFields]):
    LIMIT: ClassVar[int] = 2
    ELEMENT_TYPE = VariableFields


class Uint64List40(List[Uint64]):
    LIMIT: ClassVar[int] = 2**40
    ELEMENT_TYPE = Uint64


class DeepList(List[Uint64List40]):
    LIMIT: ClassVar[int] = 2**40
    ELEMENT_TYPE = Uint64List40


class ByteList0(ByteList):
    LIMIT = 0


class BitList0(BitList):
    LIMIT: ClassVar[int] = 0


class Uint32List0(List[Uint32]):
    LIMIT: ClassVar[int] = 0
    ELEMENT_TYPE = Uint32


class ByteList8List0(List[ByteList8]):
    LIMIT: ClassVar[int] = 0
    ELEMENT_TYPE = ByteList8


class ZeroLimits(Container):
    a: Uint64
    b: Uint32List0
    c: BitList0
    d: ByteList0
    e: ByteList8List0


# Types with lengths near 2^64, where an encoding position plus a length, or 4 times a
# length, does not fit in 64 bits.
class ByteList1(ByteList):
    LIMIT = 1


class ByteList1Vector62(Vector[ByteList1]):
    LENGTH: ClassVar[int] = 2**62    # its offset table would take 2^64 bytes
    ELEMENT_TYPE = ByteList1


class BytesHuge(ByteVector):
    LENGTH = 2**64 - 64


class HugeField(Container):
    v: BytesHuge


SMALL_TYPES = (Uint8, Uint32, Uint64, Boolean, Bytes4, ByteList8, Bits1, Bits7, Bits9, BitList8,
               BitList16, Uint32List4, Bytes4List3, Uint64Vector2, BooleanVector3, FixedFields,
               VariableFields, ByteList8List3, ByteList8Vector2, Nested, VariableFieldsList2,
               ByteList0, BitList0, Uint32List0, ByteList8List0, ZeroLimits)
PATH_ONLY_TYPES = (DeepList,)

# Encodings of the types above that the spec rejects before it reads past them.
EDGE_INPUTS = (
    (ByteList1Vector62, b"\x04\x00\x00\x00"),
    (ByteList1Vector62, b"\x00\x00\x00\x00"),
)

# Size reject cases: (label, type, encoding, fault). No buffer holds a value of the type,
# so only ssz_deserialize_size runs them. The Python spec cannot decode them:
# ByteVector.deserialize reads LENGTH bytes with io.BytesIO.read, which raises
# OverflowError for a length above 2^63 - 1. The fault comes from the Lean reference
# Ssz.Reference.V010.decodeBytes (lean/Reference/SszReference/Reference/V010.lean),
# evaluated with #eval and proved as a theorem in a scratch Lean file: the read of
# LENGTH bytes at position 0 of 16 bytes is short.
SIZE_REJECTS = (
    ("hand/HugeField/truncated-1", HugeField, bytes(16), "TRUNCATED"),
)


def fields(t):
    return list(t._FIELD_TYPES)


def limit_of(t):
    if issubclass(t, (ByteVector, BitVector, Vector)):
        return t.declared_length()
    return t.declared_limit()


def random_value(t, rng, fill):
    """A value of t. fill picks list sizes: empty, one, full or random."""
    def count(limit):
        return {"empty": 0, "one": min(1, limit), "full": min(limit, 16)}.get(
            fill, rng.randint(0, min(limit, 4)))
    def pcount():
        """The size of a progressive list or bit list, which has no limit."""
        return {"empty": 0, "one": 1, "full": 40}.get(fill, rng.randint(0, 4))
    if issubclass(t, Boolean):
        return Boolean(rng.random() < 0.5)
    if issubclass(t, BaseUint):
        return t(rng.getrandbits(8 * t.BYTE_LENGTH))
    if issubclass(t, ByteVector):
        return t(rng.randbytes(t.declared_length()))
    if issubclass(t, ByteList):
        return t(data=rng.randbytes(count(t.declared_limit())))
    if issubclass(t, BitVector):
        return t(data=[Boolean(rng.random() < 0.5) for _ in range(t.declared_length())])
    if issubclass(t, BitList):
        return t(data=[Boolean(rng.random() < 0.5) for _ in range(count(t.declared_limit()))])
    if issubclass(t, ProgressiveBitList):
        return t(data=[Boolean(rng.random() < 0.5) for _ in range(pcount())])
    if issubclass(t, ProgressiveList):
        return t(data=[random_value(t.ELEMENT_TYPE, rng, fill) for _ in range(pcount())])
    if issubclass(t, Vector):
        return t(data=[random_value(t.ELEMENT_TYPE, rng, fill) for _ in range(t.declared_length())])
    if issubclass(t, List):
        return t(data=[random_value(t.ELEMENT_TYPE, rng, fill) for _ in range(count(t.declared_limit()))])
    return t(**{name: random_value(ft, rng, fill) for name, ft in fields(t)})


def decode(t, data):
    """(fault name, None) when the spec rejects data, else (None, value)."""
    try:
        return None, t.decode_bytes(data)
    except SSZError as e:
        return e.fault.name, None


def changed_copies(e, rng):
    """Encodings near e: cut, extended, and with one byte changed."""
    out = [b"", e[:-1], e[: len(e) // 2], e + b"\x00", e + b"\x01", e + bytes(4), e + e[-4:]]
    if len(e) <= 256:
        positions = range(len(e))
    else:
        positions = sorted(set(range(96)) | set(range(len(e) - 8, len(e)))
                           | set(rng.sample(range(len(e)), 32)))
    for i in positions:
        for b in ((e[i] + 1) & 255, (e[i] - 1) & 255, e[i] ^ 0x80, 0x00, 0xFF):
            if b != e[i]:
                out.append(e[:i] + bytes([b]) + e[i + 1:])
    return out


def decode_cases(seeds, seed=SEED):
    """
    seeds: (label, type, [valid encodings]). Returns (static, reject, seen):
    static holds (label, type, encoding, root), reject holds (label, type,
    encoding, fault), and seen the fault names that came out.
    """
    rng = random.Random(seed)
    static, reject, seen = [], [], set()
    for label, t, encodings in seeds:
        kept, accepted, done = {}, 0, set(encodings)
        if label.startswith("small/"):
            for i, e in enumerate(encodings, 1):
                fault, value = decode(t, e)
                if fault is not None:
                    raise ValueError(f"{label}: the spec rejects its own encoding with {fault}")
                static.append((f"{label}/valid-{i}", t, e, bytes(value.hash_tree_root())))
        for e in encodings:
            for m in changed_copies(e, rng):
                if m in done:
                    continue
                done.add(m)
                fault, value = decode(t, m)
                if fault is None:
                    if accepted < ACCEPTED_PER_TYPE:
                        accepted += 1
                        static.append((f"{label}/accepted-{accepted}", t, m, bytes(value.hash_tree_root())))
                    continue
                if kept.get(fault, 0) < REJECTS_PER_FAULT:
                    kept[fault] = kept.get(fault, 0) + 1
                    seen.add(fault)
                    reject.append((f"{label}/{fault.lower()}-{kept[fault]}", t, m, fault))
    return static, reject, seen


def edge_cases():
    """(label, type, encoding, fault) for each EDGE_INPUTS encoding. The spec must reject it."""
    cases, kept = [], {}
    for t, e in EDGE_INPUTS:
        fault, _ = decode(t, e)
        if fault is None:
            raise ValueError(f"{t.__name__}: the spec accepts {e.hex()}")
        kept[(t, fault)] = kept.get((t, fault), 0) + 1
        cases.append((f"edge/{t.__name__}/{fault.lower()}-{kept[(t, fault)]}", t, e, fault))
    return cases


def small_seeds():
    """Valid values of the small types: empty, one, full and random sizes."""
    rng = random.Random(SEED + 1)
    seeds = []
    for t in SMALL_TYPES:
        encodings = []
        for fill in ("empty", "one", "full", "random", "random"):
            e = random_value(t, rng, fill).encode_bytes()
            if e not in encodings:
                encodings.append(e)
        seeds.append((f"small/{t.__name__}", t, encodings))
    return seeds


def path_step(t, rng):
    """One random step from type t: (spec step, our u64 step)."""
    r = rng.random()
    if issubclass(t, Container):
        names = [name for name, _ in fields(t)]
        if r < 0.12:
            return "no_such_field", len(names)
        if r < 0.2:
            return LENGTH_KEY, STEP_LENGTH
        i = rng.randrange(len(names))
        return names[i], i
    if issubclass(t, (ByteVector, ByteList, BitVector, BitList, Vector, List)):
        limit = limit_of(t)
        if r < 0.12:
            return limit, limit
        if r < 0.24:
            return LENGTH_KEY, STEP_LENGTH
        if limit == 0:
            return 0, 0    # a list with limit 0 has no position
        p = rng.choice((0, limit - 1, rng.randrange(limit)))
        return p, p
    return (LENGTH_KEY, STEP_LENGTH) if r < 0.3 else (0, 0)


def path_cases(types):
    """
    types: (label, type). Returns (cases, seen): cases hold (label, type, our
    steps, expected fault or None, expected index).
    """
    rng = random.Random(SEED + 2)
    cases, seen = [], set()
    for label, t in types:
        for walk in range(WALKS_PER_TYPE):
            spec_path, steps, current = [], [], t
            for _ in range(rng.randint(1, 6)):
                spec_step, step = path_step(current, rng) if current else (0, 0)
                spec_path.append(spec_step)
                steps.append(step)
                try:
                    current = None if spec_step == LENGTH_KEY else element_type(current, spec_step)
                except (SSZError, AttributeError, TypeError):
                    current = None
            try:
                index, fault = get_generalized_index(t, *spec_path), None
                if index >= 1 << 64:
                    index, fault = 0, "GINDEX_TOO_LARGE"
            except SSZError as e:
                index, fault = 0, e.fault.name
            if fault:
                seen.add(fault)
            cases.append((f"{label}/walk-{walk}", t, steps, fault, index))
    return cases, seen


def proof_cases(values):
    """
    values: (label, type, value). Returns (cases, seen): cases hold (label, type,
    encoding, generalized index, expected fault or None, branch).
    """
    rng = random.Random(SEED + 3)
    cases, seen = [], set()
    for label, t, value in values:
        encoding = value.encode_bytes()
        kept, done = {}, set()
        indices = [0, 1]
        for _ in range(DESCENTS_PER_VALUE):
            g = 1
            for _ in range(rng.randint(1, 48)):
                g = 2 * g + (rng.random() < 0.3)
            indices.append(g)
        for g in indices:
            if g in done or g >= 1 << 64:
                continue
            done.add(g)
            try:
                branch, fault = [bytes(n) for n in build_proof(value, g)], None
            except SSZError as e:
                branch, fault = [], e.fault.name
            key = fault or "OK"
            if kept.get(key, 0) >= PROOFS_PER_OUTCOME:
                continue
            kept[key] = kept.get(key, 0) + 1
            if fault:
                seen.add(fault)
            cases.append((f"{label}/{key.lower()}-{kept[key]}", t, encoding, g, fault, branch))
    return cases, seen


def small_values():
    """Values of the small types for proofs, with lists part full so gaps exist."""
    rng = random.Random(SEED + 4)
    return [(f"small/{t.__name__}", t, random_value(t, rng, "one"))
            for t in (Uint32List4, Bytes4List3, BitList16, ByteList8List3, VariableFieldsList2, Nested)]


# ---------------------------------------------------------------- Progressive types
#
# Small progressive types (ProgressiveList, ProgressiveBitList, ProgressiveContainer;
# EIP-7916, EIP-7495). Every expected result comes from the ssz-specs v0.1.0 Python
# code. The cases are appended after the old ones and use their own random generators,
# so no old case changes.

PROGRESSIVE_SEED = 20261204
# Leaf counts at and around the edges of the spine levels (levels end at 1, 5, 21, 85, 341 leaves).
LEAF_COUNTS = (0, 1, 2, 3, 4, 5, 6, 20, 21, 22, 23, 84, 85, 86, 87)
# Bit counts around chunk and spine level edges.
BIT_COUNTS = (0, 1, 7, 8, 9, 255, 256, 257, 511, 512, 513, 1280, 1281, 5376, 5377, 21760, 21761)
# Chunk numbers that sit at the edges of spine levels.
EDGE_CHUNKS = (0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 22, 23, 84, 85, 86, 87, 340, 341, 342)
# Positions of a list, from the first spine levels up to the largest a step can name.
POSITIONS = (0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 22, 84, 85, 86, 2**10, 2**20, 2**30, 2**40, 2**42,
             2**50, 2**60, 2**63, 2**64 - 3)


class PListUint8(ProgressiveList[Uint8]):
    ELEMENT_TYPE = Uint8


class PListUint64(ProgressiveList[Uint64]):
    ELEMENT_TYPE = Uint64


class PListBool(ProgressiveList[Boolean]):
    ELEMENT_TYPE = Boolean


class PListBytes4(ProgressiveList[Bytes4]):
    ELEMENT_TYPE = Bytes4


class PListFixed(ProgressiveList[FixedFields]):
    ELEMENT_TYPE = FixedFields


class PListVariable(ProgressiveList[VariableFields]):
    ELEMENT_TYPE = VariableFields


class PListPList(ProgressiveList[PListUint8]):
    ELEMENT_TYPE = PListUint8


class PListBitLists(ProgressiveList[ProgressiveBitList]):
    ELEMENT_TYPE = ProgressiveBitList


class PFixed(ProgressiveContainer):
    ACTIVE_FIELDS = (1, 0, 1, 1)
    a: Uint8
    b: Uint32
    c: Bits7


class PLeadingGap(ProgressiveContainer):
    ACTIVE_FIELDS = (0, 1, 1)
    x: Uint64
    y: Boolean


class PVariable(ProgressiveContainer):
    ACTIVE_FIELDS = (1, 1, 0, 0, 1)
    a: Uint64
    b: Uint32List4
    c: PListUint8


class PSingle(ProgressiveContainer):
    ACTIVE_FIELDS = (1,)
    a: Uint32


class PEdge22(ProgressiveContainer):
    ACTIVE_FIELDS = (1, *([0] * 20), 1)
    first: Uint64
    last: Uint8


class PEdge86(ProgressiveContainer):
    ACTIVE_FIELDS = active_fields(width=86, gaps=tuple(range(1, 85)))
    first: Uint8
    last: PListUint64


class PWide(ProgressiveContainer):
    ACTIVE_FIELDS = active_fields(width=256, gaps=tuple(range(1, 255)))
    first: Uint8
    last: Uint32List4


class PFull6(ProgressiveContainer):
    ACTIVE_FIELDS = (1, 1, 1, 1, 1, 1)
    a: Uint8
    b: PFixed
    c: PListVariable
    d: ProgressiveBitList
    e: Uint64
    f: ByteList8


class POuter(ProgressiveContainer):
    ACTIVE_FIELDS = (1, 0, 1)
    head: Uint8
    inner: PFixed


class PHolder(Container):
    tag: Uint8
    shape: PFixed
    items: PListVariable
    bits: ProgressiveBitList


class PVariableList2(List[PVariable]):
    LIMIT: ClassVar[int] = 2
    ELEMENT_TYPE = PVariable


class PFixedVector2(Vector[PFixed]):
    LENGTH: ClassVar[int] = 2
    ELEMENT_TYPE = PFixed


class PListPVariable(ProgressiveList[PVariable]):
    ELEMENT_TYPE = PVariable


class PListPFixed(ProgressiveList[PFixed]):
    ELEMENT_TYPE = PFixed


class PNested(Container):
    x: PListPVariable
    y: PVariableList2
    z: PFixedVector2
    w: PListPList


# Types that the leaf count sweeps cover: a basic element, a fixed and a variable composite, a nested list.
SWEEP_TYPES = (PListUint8, PListUint64, PListBool, PListBytes4, PListFixed, PListVariable, PListPList,
               PListPFixed, PListPVariable, PListBitLists)
PROGRESSIVE_TYPES = SWEEP_TYPES + (
    ProgressiveBitList, PFixed, PLeadingGap, PVariable, PSingle, PEdge22, PEdge86, PWide, PFull6, POuter,
    PHolder, PVariableList2, PFixedVector2, PNested)


def is_progressive(t):
    return issubclass(t, (ProgressiveList, ProgressiveBitList, ProgressiveContainer))


def basic_width(t):
    """Bytes of one element when the list packs its elements, else 0."""
    if issubclass(t, Boolean):
        return 1
    return t.BYTE_LENGTH if issubclass(t, BaseUint) else 0


def leaf_value(t, leaves, rng, partial=False):
    """A value of the progressive list t that has exactly `leaves` leaves (a partial last chunk if asked)."""
    e = t.ELEMENT_TYPE
    if issubclass(t, ProgressiveBitList):
        return t(data=[Boolean(rng.random() < 0.5) for _ in range(leaves * 256 - (1 if partial else 0))])
    width = basic_width(e)
    count = leaves * 32 // width - (1 if partial and leaves else 0) if width else leaves
    return t(data=[random_value(e, rng, "one") for _ in range(count)])


def progressive_seeds():
    """Valid values of the small progressive types: empty, one, full and random sizes."""
    rng = random.Random(PROGRESSIVE_SEED)
    seeds = []
    for t in PROGRESSIVE_TYPES:
        encodings = []
        for fill in ("empty", "one", "full", "random", "random"):
            e = random_value(t, rng, fill).encode_bytes()
            if e not in encodings:
                encodings.append(e)
        seeds.append((f"small/{t.__name__}", t, encodings))
    return seeds


def progressive_static_cases():
    """
    (label, type, encoding, root): lists with leaf counts at the spine level edges, bit lists
    with bit counts around them, and one value of each other progressive type. The spec decodes
    each encoding to the value that gives the root.
    """
    rng = random.Random(PROGRESSIVE_SEED + 1)
    cases = []

    def add(label, t, value):
        e = value.encode_bytes()
        decoded = t.decode_bytes(e)
        if bytes(decoded.hash_tree_root()) != bytes(value.hash_tree_root()) or decoded.encode_bytes() != e:
            raise ValueError(f"{label}: the spec does not round trip its own value")
        cases.append((label, t, e, bytes(value.hash_tree_root())))

    for t in SWEEP_TYPES:
        if t is PListBitLists:
            continue
        for n in LEAF_COUNTS:
            add(f"progressive/{t.__name__}/leaves-{n}", t, leaf_value(t, n, rng))
            if basic_width(t.ELEMENT_TYPE) and n:
                add(f"progressive/{t.__name__}/leaves-{n}-partial", t, leaf_value(t, n, rng, partial=True))
    for n in BIT_COUNTS:
        add(f"progressive/ProgressiveBitList/bits-{n}", ProgressiveBitList,
            ProgressiveBitList(data=[Boolean(rng.random() < 0.5) for _ in range(n)]))
        add(f"progressive/ProgressiveBitList/ones-{n}", ProgressiveBitList,
            ProgressiveBitList(data=[Boolean(True)] * n))
    for n in (0, 1, 2, 5, 6, 21, 22):
        add(f"progressive/PListBitLists/leaves-{n}", PListBitLists,
            PListBitLists(data=[random_value(ProgressiveBitList, rng, "random") for _ in range(n)]))
    for t in PROGRESSIVE_TYPES:
        if issubclass(t, (ProgressiveContainer, Container, Vector, List)):
            for fill in ("empty", "one", "full"):
                add(f"progressive/{t.__name__}/{fill}", t, random_value(t, rng, fill))
    return cases


def spec_step(current, step):
    """The u64 step that our functions take for one spec step from type current."""
    if step == LENGTH_KEY:
        return STEP_LENGTH
    if step == ACTIVE_FIELDS_KEY:
        return STEP_ACTIVE_FIELDS
    if issubclass(current, (Container, ProgressiveContainer)):
        names = [name for name, _ in fields(current)]
        return names.index(step) if step in names else len(names)
    return step


def spec_index(t, path):
    """(expected fault or None, expected index) of a path, from the spec."""
    try:
        index, fault = get_generalized_index(t, *path), None
        if index >= 1 << 64:
            index, fault = 0, "GINDEX_TOO_LARGE"
    except SSZError as e:
        index, fault = 0, e.fault.name
    return fault, index


def step_menu(t):
    """The steps worth trying from type t, as spec steps."""
    if issubclass(t, (Container, ProgressiveContainer)):
        names = [name for name, _ in fields(t)]
        picked = names if len(names) <= 8 else names[:3] + names[-3:]
        return picked + ["no_such_field", LENGTH_KEY, ACTIVE_FIELDS_KEY]
    if issubclass(t, (BaseUint, Boolean)):
        return [0, LENGTH_KEY, ACTIVE_FIELDS_KEY]
    menu = list(POSITIONS)
    if issubclass(t, (List, ByteList, BitList, Vector, ByteVector, BitVector)):
        limit = limit_of(t)
        menu = [p for p in menu if p < limit] + [limit] + ([limit - 1] if limit else [])
    return menu + [LENGTH_KEY, ACTIVE_FIELDS_KEY]


def next_type(t, step):
    """The type a spec step reaches, or None when the path cannot go on."""
    if step in (LENGTH_KEY, ACTIVE_FIELDS_KEY):
        return None
    try:
        return element_type(t, step)
    except (SSZError, AttributeError, TypeError):
        return None


def progressive_path_cases(types, pairs=True):
    """
    types: (label, type). Returns (cases, seen) like path_cases. For each type: every one step
    path from the menu, every two step path over a short menu (when pairs is set), and random
    longer walks.
    """
    rng = random.Random(PROGRESSIVE_SEED + 2)
    cases, seen = [], set()

    def add(label, t, path):
        steps, current = [], t
        for step in path:
            steps.append(spec_step(current, step) if current is not None else (
                STEP_LENGTH if step == LENGTH_KEY else STEP_ACTIVE_FIELDS if step == ACTIVE_FIELDS_KEY else step))
            current = next_type(current, step) if current is not None else None
        fault, index = spec_index(t, path)
        if fault:
            seen.add(fault)
        cases.append((label, t, steps, fault, index))

    for label, t in types:
        for i, step in enumerate(step_menu(t)):
            add(f"{label}/step-{i}", t, [step])
        for i, first in enumerate(step_menu(t) if pairs else ()):
            inner = next_type(t, first)
            if inner is None:
                add(f"{label}/pair-{i}-mixin-first", t, [first, 0])
                continue
            menu = step_menu(inner)
            for j, second in enumerate(menu[:4] + menu[-3:]):
                add(f"{label}/pair-{i}-{j}", t, [first, second])
        for walk in range(WALKS_PER_TYPE * (2 if pairs else 1)):
            path, current = [], t
            for _ in range(rng.randint(2, 6)):
                if current is None:
                    path.append(rng.choice((0, LENGTH_KEY)))
                    continue
                step = rng.choice(step_menu(current))
                path.append(step)
                current = next_type(current, step)
            add(f"{label}/walk-{walk}", t, path)
    return cases, seen


def spine_indices(leaf_count, base):
    """Generalized indices on and around the spine below node base, for a spine of leaf_count leaves."""
    out = {base}
    for c in set(EDGE_CHUNKS) | {leaf_count - 1, leaf_count, leaf_count + 1, leaf_count + 4, leaf_count + 21}:
        if c < 0:
            continue
        g = gindex_concat(base * 2, progressive_chunk_gindex(c))
        out.update((g, g >> 1, g >> 2, g >> 3, g * 2, g * 2 + 1, g * 4, g * 4 + 3))
    spine = base
    for _ in range(9):
        out.update((spine, spine * 2, spine * 2 + 1, spine * 4, spine * 4 + 1))   # spine node, its subtree, the rest
        spine = spine * 2 + 1
    return out


def node_paths(value, rng, depth=0):
    """Spec paths to nodes inside value: fields, a spread of positions and the mixed in words."""
    yield ()
    t = type(value)
    if isinstance(value, int) or depth > 3:    # a basic value or a byte holds nothing inside
        return
    if isinstance(value, (Container, ProgressiveContainer)):
        names = [name for name, _ in fields(t)]
        if isinstance(value, ProgressiveContainer):
            yield (ACTIVE_FIELDS_KEY,)
        picked = names if len(names) <= 8 else sorted(rng.sample(names, 8), key=names.index)
        for name in picked:
            for rest in node_paths(getattr(value, name), rng, depth + 1):
                yield (name, *rest)
        return
    if isinstance(value, ByteVector | BitVector):
        return
    count = len(value)
    if isinstance(value, (ByteList, BitList, ProgressiveBitList, List, ProgressiveList)):
        yield (LENGTH_KEY,)
    positions = sorted({p for p in (0, 1, 2, 5, 6, 21, 22, 85, count - 1, count) if 0 <= p <= count})
    if count > 8:
        positions = sorted(set(positions[:6] + positions[-3:] + [rng.randrange(count)]))
    for p in positions:
        if p >= count:
            yield (p,)
            continue
        for rest in node_paths(value[p], rng, depth + 1):
            yield (p, *rest)


def progressive_indices(value, rng, cap):
    """Generalized indices to try on value: the spine nodes, subtrees, gaps and mixins, and nodes inside."""
    t = type(value)
    found = {0, 1, 2, 3, 6, 7, 12, 13, 14, 15}
    layout = merkle_layout(value)
    if layout.limit is None:
        found |= spine_indices(layout.leaf_count, 1)
    paths = list(node_paths(value, rng))
    if len(paths) > cap:
        paths = rng.sample(paths, cap)
    for path in paths:
        try:
            g = get_generalized_index(t, *path)
        except SSZError:
            continue
        found.update((g, g * 2, g * 2 + 1, g >> 1, g ^ 1, g * 4 + 1))
    return sorted(i for i in found if 0 <= i < 1 << 64)


def progressive_proof_cases(values, cap=60, per_outcome=None):
    """
    values: (label, type, value). Returns (cases, seen) like proof_cases, with indices chosen
    to reach the spine nodes, the subtrees, the gaps, the mixed in words and the nodes inside.
    With per_outcome set, each value keeps that many cases for each outcome, picked at random
    (the encoding of a large value is repeated in every case).
    """
    rng = random.Random(PROGRESSIVE_SEED + 3)
    cases, seen = [], set()
    for label, t, value in values:
        encoding = value.encode_bytes()
        kept = {}
        indices = progressive_indices(value, rng, cap)
        if per_outcome:
            rng.shuffle(indices)
        for g in indices:
            try:
                branch, fault = [bytes(n) for n in build_proof(value, g)], None
            except SSZError as e:
                branch, fault = [], e.fault.name
            key = fault or "OK"
            if per_outcome and kept.get(key, 0) >= per_outcome:
                continue
            kept[key] = kept.get(key, 0) + 1
            if fault:
                seen.add(fault)
            cases.append((f"{label}/{key.lower()}-{kept[key]}", t, encoding, g, fault, branch))
    return cases, seen


def progressive_values():
    """Values of the small progressive types for proofs, with leaf counts at the spine level edges."""
    rng = random.Random(PROGRESSIVE_SEED + 4)
    values = []
    for t in SWEEP_TYPES:
        for n in (0, 1, 2, 5, 6, 21, 22, 86):
            if t is PListBitLists and n > 22:
                continue
            value = (PListBitLists(data=[random_value(ProgressiveBitList, rng, "random") for _ in range(n)])
                     if t is PListBitLists else leaf_value(t, n, rng))
            values.append((f"progressive/{t.__name__}/leaves-{n}", t, value))
    for n in (0, 1, 255, 256, 257, 1281):
        values.append((f"progressive/ProgressiveBitList/bits-{n}", ProgressiveBitList,
                       ProgressiveBitList(data=[Boolean(rng.random() < 0.5) for _ in range(n)])))
    for t in PROGRESSIVE_TYPES:
        if issubclass(t, (ProgressiveContainer, Container, Vector, List)):
            for fill in ("one", "full"):
                values.append((f"progressive/{t.__name__}/{fill}", t, random_value(t, rng, fill)))
    return values
