import SszReference.Reference.Encode
import SszReference.Reference.GindexWalk

/-!
Loop-level reference of `ssz_encode_value`, one step per branch of the assembly
(asm/core/arm64/ssz.s, `ssz_encode_value`; the x86-64 and RISC-V files take the same
steps), and of the two L2 callers `ssz_serialize` and `ssz_serialize_size`.

The walk state is `out`: the bytes from the cursor's first `out` to its current
`out`. `cursor.out` is the first `out` plus `out.size`, in both modes. When
`ctx.write` is 1 the bytes are the memory there; when it is 0 only the size counts.
An offset entry is first left as 4 bytes that the assembly does not write
(`holeBytes`, label 41 and label 70) and later written in place (`patchOffset`);
every such entry is written before the call returns.

One step, as the assembly takes it (labels of the ARM64 file):
- `slot.form` not 0 (`SSZ_FORM_NESTED` or `SSZ_FORM_TOP`): a container encodes its
  fields from `p` (label 40); any other kind has its `PartRef` at `p + 8`, its offset
  from `p` (label 30);
- `slot.form` 0, `ssz_size` 0: a `PartRef` at `p`, its offset from `b` (label 30);
- `slot.form` 0, a container: the fields from `p` (label 40);
- `slot.form` 0, a vector: its `length` entries from `p` (label 20, then 60);
- `slot.form` 0, any other fixed-size kind: its `ssz_size` bytes at `p` (`COPY_OUT`).

A part at `a = b + offset` with `count` entries (label 30):
- container: the nested value at `a` (label 40);
- `ByteList`: `count` bytes;
- `BitList`: `ceil(count / 8)` bytes, then the delimiter: a new byte 1 when
  `count mod 8 = 0`, else bit `count mod 8` set in the last byte (`markDelimiter`);
- vector or list: `count` entries from `a` (label 60).

Entries of node `e` from `a` (label 60):
- `ssz_size` not 0 and kind at most `Boolean`: `count × ssz_size` bytes at `a`;
- `ssz_size` not 0, composite: entry `k` in place at `a + k × mem_size`;
- `ssz_size` 0: `4 × count` offset bytes, then for each entry `k` its offset (the bytes
  written so far from the table start) at the table start plus `4k`, then the nested
  value at `walkFrom k a` (stepping by size headers).

A container at `v` (label 40), fields in declaration order, two passes:
- pass 1: a field with flag bit 0 set (variable size) leaves a 4-byte offset entry;
  any other field encodes in place at `v + mem_offset`, offsets from `v`;
- pass 2: each variable field writes its offset (the bytes written so far from the
  container's start) at the start plus `ssz_offset`, then encodes from its `PartRef` at
  `v + mem_offset`, offsets from `v`.

The recursion goes through `encWalk` with fuel; each call spends one unit.
`lean/Proofs/SszProofs/Reference/EncodeWalk*.lean` relates the walk to
`Reference.encodeValue` and EthLib `serialize`.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout

/-- The recursive call `ssz_encode_value(ctx, node, slot, cursor)` with node number,
slot and the bytes written so far. -/
abbrev EncChild := Nat → SlotRef → ByteArray → ByteArray

/-- Bytes the assembly moves `cursor.out` past without writing them yet. -/
def holeBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The low 32 bits of `v`, little-endian, as `str w` stores them. -/
def u32Bytes (v : Nat) : ByteArray :=
  ⟨Array.ofFn (n := 4) fun i => UInt8.ofNat (v / 256 ^ i.val)⟩

/-- Write the 4-byte offset `v` at `at_` of the bytes so far. -/
def patchOffset (out : ByteArray) (at_ v : Nat) : ByteArray :=
  out.extract 0 at_ ++ u32Bytes v ++ out.extract (at_ + 4) out.size

/-- The `BitList` delimiter after `ceil(count / 8)` data bytes. -/
def markDelimiter (out : ByteArray) (count : Nat) : ByteArray :=
  if count % 8 = 0 then out.push 1
  else out.set! (out.size - 1) (out[out.size - 1]! ||| ((1 : UInt8) <<< UInt8.ofNat (count % 8)))

/-- A field with flag bit 0 set is of a variable-size type (`tbz x10, #0`). -/
def fieldVariable (f : TypeField) : Bool := f.flags % 2 = 1

/-- The field records of container node `n`, as the assembly walks them. -/
def fieldRecs (D : Descriptor) (n : TypeNode) : List TypeField :=
  (List.range n.length).map fun k => fieldRec D (n.element + k)

/-- Label 60: `count` entries of node `e` from `a`. -/
def encElems (D : Descriptor) (m : Memory) (child : EncChild) (e count a : Nat) (out : ByteArray) :
    ByteArray :=
  let en := nodeRec D e
  if en.sszSize ≠ 0 then
    if en.kind ≤ kindBoolean then out ++ bytesAt m a (count * en.sszSize)
    else (List.range count).foldl
      (fun o k => child e ⟨a + k * en.memSize, a + k * en.memSize, formPlace⟩ o) out
  else
    let start := out.size
    (List.range count).foldl
      (fun o k => child e ⟨walkFrom m k a, walkFrom m k a, formNested⟩
        (patchOffset o (start + 4 * k) (o.size - start)))
      (out ++ holeBytes (4 * count))

/-- Label 40, pass 1 over the fields of a container at `v`. -/
def encFixedPass (child : EncChild) (v : Nat) (fs : List TypeField) (out : ByteArray) : ByteArray :=
  fs.foldl (fun o f =>
    if fieldVariable f then o ++ holeBytes 4 else child f.node ⟨v + f.memOffset, v, formPlace⟩ o) out

/-- Label 40, pass 2: the variable fields, each after its offset. -/
def encVarPass (child : EncChild) (v start : Nat) (fs : List TypeField) (out : ByteArray) : ByteArray :=
  fs.foldl (fun o f =>
    if fieldVariable f then
      child f.node ⟨v + f.memOffset, v, formPlace⟩ (patchOffset o (start + f.sszOffset) (o.size - start))
    else o) out

/-- Label 40: a container at `v`. -/
def encFields (D : Descriptor) (child : EncChild) (n : TypeNode) (v : Nat) (out : ByteArray) : ByteArray :=
  let fs := fieldRecs D n
  encVarPass child v out.size fs (encFixedPass child v fs out)

/-- Label 30: the value of node `n` whose `PartRef` is at `r`, its offset from `b`. -/
def encPart (D : Descriptor) (m : Memory) (child : EncChild) (n : TypeNode) (r b : Nat) (out : ByteArray) :
    ByteArray :=
  let a := b + partOffset m r
  let count := partCount m r
  if n.kind = kindContainer then encFields D child n a out
  else if n.kind = kindByteList then out ++ bytesAt m a count
  else if n.kind = kindBitList then markDelimiter (out ++ bytesAt m a ((count + 7) / 8)) count
  else encElems D m child n.element count a out

/-- One call of `ssz_encode_value` for node number `i` and slot `s`, its recursive
calls being `child`. -/
def encStep (D : Descriptor) (m : Memory) (child : EncChild) (i : Nat) (s : SlotRef) (out : ByteArray) :
    ByteArray :=
  let n := nodeRec D i
  if s.form ≠ formPlace then
    if n.kind = kindContainer then encFields D child n s.p out
    else encPart D m child n (s.p + 8) s.p out
  else if n.sszSize = 0 then encPart D m child n s.p s.b out
  else if n.kind = kindContainer then encFields D child n s.p out
  else if n.kind = kindVector then encElems D m child n.element n.length s.p out
  else out ++ bytesAt m s.p n.sszSize

/-- The walk with `fuel` levels of calls left. -/
def encWalk (D : Descriptor) (m : Memory) : Nat → EncChild
  | 0, _, _, out => out
  | fuel + 1, i, s, out => encStep D m (encWalk D m fuel) i s out

/-- The bytes `ssz_encode_value` appends for node `i` and slot `s`. -/
def encodeWalk (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : ByteArray :=
  encWalk D m (valueFuel D) i s ByteArray.empty

/-- The slot the L2 entries build for the caller's value at `v`: `p` and `b` are `v`,
`form` is `SSZ_FORM_TOP` (2) for a variable-size root type, else 0. -/
def topSlot (D : Descriptor) (v : Nat) : SlotRef :=
  ⟨v, v, if (nodeRec D D.root).sszSize = 0 then formTop else formPlace⟩

/-- `ssz_serialize_size`: `BUFFER_TOO_SMALL` when `scratch` is too small, else 24
plus the measured length. -/
def serializeSizeWalk (D : Descriptor) (m : Memory) (v scratchSize : Nat) : Except Nat Nat :=
  if scratchSize < (nodeRec D D.root).scratch then .error Status.BUFFER_TOO_SMALL
  else .ok (24 + (encodeWalk D m D.root (topSlot D v)).size)

/-- `ssz_serialize`: `BUFFER_TOO_SMALL` when `scratch` is too small, then when the
`serialized` size is below 24 plus the measured length; else the encoding, which the
write pass puts at `serialized + 24`, with `offset` 24 and `count` its length. -/
def serializeWalk (D : Descriptor) (m : Memory) (v scratchSize outSize : Nat) : Except Nat ByteArray :=
  if scratchSize < (nodeRec D D.root).scratch then .error Status.BUFFER_TOO_SMALL
  else
    let bytes := encodeWalk D m D.root (topSlot D v)
    if outSize < 24 + bytes.size then .error Status.BUFFER_TOO_SMALL else .ok bytes

end Ssz.Reference
