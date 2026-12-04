import SszReference.Reference.EncodeWalk
import SszReference.Reference.DecodeValue

/-!
Loop-level reference of `ssz_decode_value`, one step per branch of the assembly
(asm/core/arm64/ssz.s, `ssz_decode_value`, labels as there; the x86-64 and RISC-V
files take the same steps), and of the top-level macro `DE_TOP` with the two L2
callers `ssz_deserialize` and `ssz_deserialize_size`.

The walk state is the cursor (`pos`, `next`) and the list of stores the call makes
when `ctx.write` is 1, in order (`writes`: an address and the bytes stored there).
When `ctx.write` is 0 no store is made; the cursor moves the same way. A refusal is
`.error code`; the assembly then restores the cursor as it was at entry (label 280),
so a refusal leaves no state.

Every number is a Nat. The assembly keeps them in u64 registers. It compares a length
with `ctx.end − cursor.pos` before it adds the length to `cursor.pos` (labels 10, 31, 33
and 60), so no sum on `cursor.pos` wraps. When `ctx.write` is 0 it does not use
`cursor.next` or a slot address as an address: they are the walk's numbers modulo 2^64,
and an accepted call ends with `cursor.next` below 2^62 (`MeasureOk`). When `ctx.write`
is 1 the entry condition `WriteOk` keeps them inside the value region.

One call for node `i`, slot `s` (`p`, `b`, `form`), scope `scope` and `ctx.end` `e`:
- `form` not 0: `cursor.next := p + value_fixed`; a container reads its fields at
  `p` (label 40), any other kind has its `PartRef` at `p + 8`, offsets from `p` (30);
- `form` 0, `ssz_size` 0: `PartRef` at `p`, offsets from `b` (label 30);
- `form` 0, container: fields at `p` (label 40);
- `form` 0, vector: `scope ≠ ssz_size` is `SCOPE`, then each entry `k` at
  `p + k × mem_size`, scope its element's `ssz_size` (label 20);
- `form` 0, other kinds (label 10): `scope ≠ ssz_size` is `SCOPE`; `pos + ssz_size > e`
  is `TRUNCATED`; a `Boolean` byte above 1 is `NOT_A_BIT`; a `BitVector` whose length
  is not a multiple of 8 with a set bit at or above `length mod 8` in its last byte is
  `PADDING_BITS`; else `pos` moves past the bytes and they are copied to `p`.
- after acceptance (label 288) a `SSZ_FORM_NESTED` value stores its size
  `next − p` at `p`.

Label 30, the part of node `n`, its `PartRef` at `r`, offsets from `b`:
- container: decode the node again as a nested value at `next` (same scope), then
  store the `PartRef` (`next` at entry − `b`, 1);
- `ByteList`: `scope > length` is `LIMIT`; `pos + scope > e` is `TRUNCATED`; else the
  `PartRef` (`next − b`, `scope`), the bytes copied to `next`, `next` past them rounded
  up to 8;
- `BitList`: `pos + scope > e` is `TRUNCATED`; `scope = 0` is `EMPTY_ENCODING`; a last
  byte 0 is `NO_DELIMITER` when every byte is 0, else `TRAILING_ZEROS`; the bit count
  is `d + 8 (scope − 1)` with `d` the delimiter's bit in the last byte; above `length`
  is `LIMIT`; else the `PartRef`, `ceil(bits / 8)` bytes copied, the delimiter bit
  cleared in the last copied byte when `d ≠ 0`, `next` rounded up to 8;
- vector or list (label 50) of element `en`:
  - `en.ssz_size ≠ 0`: `scope = 0` stores the `PartRef` (`next − b`, 0) (label 55);
    `scope mod ssz_size ≠ 0` is `SCOPE_UNDIVIDED`; `count > length` is `LIMIT`; else the
    `PartRef`, `next` past `count × mem_size` rounded up to 8, then each entry `k` at
    `next + k × mem_size` (offsets from `b`);
  - `en.ssz_size = 0` (label 60): a vector needs `scope ≥ 4 length`
    (`SCOPE_TOO_SMALL`), the table within `e` (`TRUNCATED`) and a first offset of
    `4 length` (`FIRST_OFFSET`); a list with scope 0 is empty (label 55), else needs
    `scope ≥ 4` (`SCOPE_TOO_SMALL`), 4 bytes within `e` (`TRUNCATED`), a first offset
    at least 4 (`OFFSET_BELOW_TABLE`), a multiple of 4 (`OFFSET_UNALIGNED`), at most
    `scope` (`OFFSET_PAST_SCOPE`), `count = offset / 4` at most `length` (`LIMIT`) and
    the table within `e` (`TRUNCATED`); then each offset (label 65) is at most the next
    (`OFFSET_UNORDERED`) and the last at most `scope` (`OFFSET_PAST_SCOPE`); then the
    `PartRef`, `pos` past the table, and each entry `k` as a nested value at the
    current `next`, scope the distance to the next offset (or to `scope`).

Label 40, a container at `v`, its fields in declaration order:
- pass 1 (label 41): a variable field (flag bit 0) needs 4 bytes within `e`
  (`TRUNCATED`) and moves `pos` past them; a fixed field decodes in place at
  `v + mem_offset`, offsets from `v`, scope its `ssz_size`;
- with no variable field, bytes read `≠ scope` is `SCOPE`;
- else the first variable field's offset must be the bytes read (`FIRST_OFFSET`); each
  variable field's end (the next variable field's offset, or `scope`) must not be below
  its start: `OFFSET_UNORDERED`, or `OFFSET_PAST_SCOPE` for the last (label 47); then
  each variable field decodes from its `PartRef` at `v + mem_offset`, offsets from `v`,
  scope its end − start (label 49).

`DE_TOP`: `ctx.end` is the encoding's end, `pos` its start, `p` and `b` the value start,
`scope` the encoding length. A fixed-size root that is neither a container nor a vector
must have exactly `ssz_size` bytes: else `COUNT` for a `ByteVector`, `TRUNCATED` for the
others. A fixed-size root decodes at `SSZ_FORM_PLACE` with `next = v + mem_size` and
size `mem_size`; a variable-size root at `SSZ_FORM_TOP`, size `next − v`. Except for a
`ByteList` or `BitList` root, `pos ≠ end` is `TRAILING_BYTES`.

`ssz_deserialize` runs `DE_TOP` with value start 0 (measure), checks `scratch` first and
a variable value's `size` after, zeroes the value from its start (after the size field
for a variable-size type) up to the measured size, and runs `DE_TOP` again with the
value's address and `ctx.write` 1.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout

/-- The cursor and the stores made so far. -/
structure DState where
  pos : Nat
  next : Nat
  writes : List (Nat × ByteArray)
  deriving Inhabited

/-- The recursive call for node number, slot, scope and state. -/
abbrev DecChild := Nat → SlotRef → Nat → DState → Except Nat DState

/-- A u32 offset of the encoding (`ldr w`). -/
def u32At (m : Memory) (a : Nat) : Nat := readLE m a 4

/-- `WRITE_PARTREF`: the `PartRef` at `r` for a part at `part`, offsets from `b`. -/
def partRefWrite (r part b count : Nat) : Nat × ByteArray :=
  (r, u64Bytes (part - b) ++ u64Bytes count)

/-- Store `w` (made only when `ctx.write` is 1). -/
def DState.store (st : DState) (w : Nat × ByteArray) : DState := { st with writes := st.writes ++ [w] }

/-- Label 10: a uint, boolean, byte vector or bit vector in place at `p`. -/
def decLeaf (m : Memory) (n : TypeNode) (p scope e : Nat) (st : DState) : Except Nat DState :=
  if scope ≠ n.sszSize then .error Status.SCOPE
  else if e < st.pos + n.sszSize then .error Status.TRUNCATED
  else if n.kind = kindBoolean ∧ 1 < (byteAt m st.pos).toNat then .error Status.NOT_A_BIT
  else if n.kind = kindBitVector ∧ n.length % 8 ≠ 0 ∧
      (byteAt m (st.pos + n.sszSize - 1)).toNat >>> (n.length % 8) ≠ 0 then .error Status.PADDING_BITS
  else .ok ({ st with pos := st.pos + n.sszSize }.store (p, bytesAt m st.pos n.sszSize))

/-- `count` entries in place from `a`, `stride` apart, each a call with scope `esz`. -/
def decFixedEntries (child : DecChild) (e count a stride b esz : Nat) (st : DState) : Except Nat DState :=
  (List.range count).foldlM (fun st k => child e ⟨a + k * stride, b, formPlace⟩ esz st) st

/-- Label 30, `BitList`: the delimiter checks, then the part. -/
def decBitList (m : Memory) (n : TypeNode) (r b scope e : Nat) (st : DState) : Except Nat DState :=
  if e < st.pos + scope then .error Status.TRUNCATED
  else if scope = 0 then .error Status.EMPTY_ENCODING
  else
    let last := (byteAt m (st.pos + scope - 1)).toNat
    if last = 0 then
      if (List.range scope).all (fun k => (byteAt m (st.pos + k)).toNat = 0) then .error Status.NO_DELIMITER
      else .error Status.TRAILING_ZEROS
    else
      let d := Nat.log2 last
      let bits := d + 8 * (scope - 1)
      if n.length < bits then .error Status.LIMIT
      else
        let data := (bits + 7) / 8
        let c := st.next
        let st1 := ({ st with pos := st.pos + scope }.store (partRefWrite r c b bits)).store
          (c, bytesAt m st.pos data)
        let st2 := if d = 0 then st1
          else st1.store (c + data - 1,
            ⟨#[byteAt m (st.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩)
        .ok { st2 with next := c + roundUp8 data }

/-- Label 65: each offset at most the next, the last at most the scope. -/
def checkOffsets (m : Memory) (t scope count : Nat) : Except Nat Unit :=
  (List.range count).foldlM (fun _ k =>
    if k + 1 < count then
      if u32At m (t + 4 * (k + 1)) < u32At m (t + 4 * k) then .error Status.OFFSET_UNORDERED else .ok ()
    else if scope < u32At m (t + 4 * k) then .error Status.OFFSET_PAST_SCOPE else .ok ()) ()

/-- Label 67: `count` nested entries of node `e` from the table at `t`. -/
def decNestedEntries (m : Memory) (child : DecChild) (e t scope count : Nat) (st : DState) :
    Except Nat DState :=
  (List.range count).foldlM (fun st k =>
    let stop := if k + 1 < count then u32At m (t + 4 * (k + 1)) else scope
    child e ⟨st.next, st.next, formNested⟩ (stop - u32At m (t + 4 * k)) st) st

/-- Labels 60 to 67: variable-size entries of node `e`, `PartRef` at `r`, offsets from `b`. -/
def decVarEntries (m : Memory) (child : DecChild) (n : TypeNode) (r b scope e : Nat)
    (st : DState) : Except Nat DState :=
  let t := st.pos
  let table : Except Nat Nat :=
    if n.kind = kindVector then
      if scope < 4 * n.length then .error Status.SCOPE_TOO_SMALL
      else if e < t + 4 * n.length then .error Status.TRUNCATED
      else if u32At m t ≠ 4 * n.length then .error Status.FIRST_OFFSET
      else .ok n.length
    else if scope < 4 then .error Status.SCOPE_TOO_SMALL
    else if e < t + 4 then .error Status.TRUNCATED
    else
      let o := u32At m t
      if o < 4 then .error Status.OFFSET_BELOW_TABLE
      else if o % 4 ≠ 0 then .error Status.OFFSET_UNALIGNED
      else if scope < o then .error Status.OFFSET_PAST_SCOPE
      else if n.length < o / 4 then .error Status.LIMIT
      else if e < t + o then .error Status.TRUNCATED
      else .ok (o / 4)
  match table with
  | .error c => .error c
  | .ok count =>
    match checkOffsets m t scope count with
    | .error c => .error c
    | .ok () =>
      let st1 := { st with pos := t + 4 * count }.store (partRefWrite r st.next b count)
      decNestedEntries m child n.element t scope count st1

/-- Label 50: a vector or list in a part. -/
def decElems (D : Descriptor) (m : Memory) (child : DecChild) (n : TypeNode) (r b scope e : Nat)
    (st : DState) : Except Nat DState :=
  let en := nodeRec D n.element
  if en.sszSize ≠ 0 then
    if scope = 0 then .ok (st.store (partRefWrite r st.next b 0))
    else if scope % en.sszSize ≠ 0 then .error Status.SCOPE_UNDIVIDED
    else
      let count := scope / en.sszSize
      if n.length < count then .error Status.LIMIT
      else
        let c := st.next
        let st1 := { st.store (partRefWrite r c b count) with next := c + roundUp8 (en.memSize * count) }
        decFixedEntries child n.element count c en.memSize b en.sszSize st1
  else if n.kind ≠ kindVector ∧ scope = 0 then .ok (st.store (partRefWrite r st.next b 0))
  else decVarEntries m child n r b scope e st

/-- Label 30: the value of node `i` (record `n`) whose `PartRef` is at `r`, offsets from `b`. -/
def decPart (D : Descriptor) (m : Memory) (child : DecChild) (i : Nat) (n : TypeNode) (r b scope e : Nat)
    (st : DState) : Except Nat DState :=
  if n.kind = kindContainer then
    let c := st.next
    match child i ⟨c, c, formNested⟩ scope st with
    | .error code => .error code
    | .ok st1 => .ok (st1.store (partRefWrite r c b 1))
  else if n.kind = kindByteList then
    if n.length < scope then .error Status.LIMIT
    else if e < st.pos + scope then .error Status.TRUNCATED
    else
      let c := st.next
      let st1 := ({ st with pos := st.pos + scope }.store (partRefWrite r c b scope)).store
        (c, bytesAt m st.pos scope)
      .ok { st1 with next := c + roundUp8 scope }
  else if n.kind = kindBitList then decBitList m n r b scope e st
  else decElems D m child n r b scope e st

/-- A variable field with its start and end offsets (`NEXT_END`): the end is the next
variable field's offset, or the scope for the last. -/
def varSpans (m : Memory) (encStart scope : Nat) : List TypeField → List (TypeField × Nat × Nat)
  | [] => []
  | f :: rest =>
    let stop := match rest with
      | [] => scope
      | g :: _ => u32At m (encStart + g.sszOffset)
    (f, u32At m (encStart + f.sszOffset), stop) :: varSpans m encStart scope rest

/-- Label 41: pass 1 over the fields of a container at `v`. -/
def decFixedPass (D : Descriptor) (child : DecChild) (v e : Nat) (fs : List TypeField) (st : DState) :
    Except Nat DState :=
  fs.foldlM (fun st f =>
    if fieldVariable f then
      if e < st.pos + 4 then .error Status.TRUNCATED else .ok { st with pos := st.pos + 4 }
    else child f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec D f.node).sszSize st) st

/-- Label 47: no span ends below its start. -/
def checkSpans : List (TypeField × Nat × Nat) → Except Nat Unit
  | [] => .ok ()
  | (_, start, stop) :: rest =>
    if stop < start then .error (if rest.isEmpty then Status.OFFSET_PAST_SCOPE else Status.OFFSET_UNORDERED)
    else checkSpans rest

/-- Label 49: the bodies of the variable fields. -/
def decBodies (child : DecChild) (v : Nat) (spans : List (TypeField × Nat × Nat)) (st : DState) :
    Except Nat DState :=
  spans.foldlM (fun st (f, start, stop) => child f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - start) st) st

/-- Label 40: a container at `v`. -/
def decFields (D : Descriptor) (m : Memory) (child : DecChild) (n : TypeNode) (v scope e : Nat)
    (st : DState) : Except Nat DState :=
  let fs := fieldRecs D n
  let encStart := st.pos
  match decFixedPass D child v e fs st with
  | .error c => .error c
  | .ok st1 =>
    let read := st1.pos - encStart
    match fs.filter fieldVariable with
    | [] => if scope ≠ read then .error Status.SCOPE else .ok st1
    | f0 :: rest =>
      if u32At m (encStart + f0.sszOffset) ≠ read then .error Status.FIRST_OFFSET
      else
        let spans := varSpans m encStart scope (f0 :: rest)
        match checkSpans spans with
        | .error c => .error c
        | .ok () => decBodies child v spans st1

/-- Label 288: a nested value stores its size. -/
def decFinish (s : SlotRef) (r : Except Nat DState) : Except Nat DState :=
  match r with
  | .error c => .error c
  | .ok st => if s.form = formNested then .ok (st.store (s.p, u64Bytes (st.next - s.p))) else .ok st

/-- One call of `ssz_decode_value` for node number `i`, slot `s`, scope and `ctx.end`
`e`, its recursive calls being `child`. -/
def decStep (D : Descriptor) (m : Memory) (child : DecChild) (e i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) : Except Nat DState :=
  let n := nodeRec D i
  decFinish s <|
    if s.form ≠ formPlace then
      let st0 := { st with next := s.p + n.valueFixed }
      if n.kind = kindContainer then decFields D m child n s.p scope e st0
      else decPart D m child i n (s.p + 8) s.p scope e st0
    else if n.sszSize = 0 then decPart D m child i n s.p s.b scope e st
    else if n.kind = kindContainer then decFields D m child n s.p scope e st
    else if n.kind = kindVector then
      if scope ≠ n.sszSize then .error Status.SCOPE
      else
        let en := nodeRec D n.element
        decFixedEntries child n.element n.length s.p en.memSize s.b en.sszSize st
    else decLeaf m n s.p scope e st

/-- The walk with `fuel` levels of calls left, for `ctx.end` `e`. -/
def decWalk (D : Descriptor) (m : Memory) (e : Nat) : Nat → DecChild
  | 0, _, _, _, _ => .error noCode
  | fuel + 1, i, s, scope, st => decStep D m (decWalk D m e fuel) e i s scope st

/-- `DE_TOP` for the value start `v` (0 when measuring) and the encoding of `count`
bytes at `start`: the state after the top call and the size of the value, or the
status. -/
def deTopWalk (D : Descriptor) (m : Memory) (v start count : Nat) : Except Nat (DState × Nat) :=
  let e := start + count
  let n := nodeRec D D.root
  if n.sszSize ≠ 0 then
    if n.kind ≠ kindContainer ∧ n.kind ≠ kindVector ∧ count ≠ n.sszSize then
      .error (if n.kind = kindByteVector then Status.COUNT else Status.TRUNCATED)
    else
      match decWalk D m e (valueFuel D) D.root ⟨v, v, formPlace⟩ count ⟨start, v + n.memSize, []⟩ with
      | .error c => .error c
      | .ok st => if st.pos ≠ e then .error Status.TRAILING_BYTES else .ok (st, n.memSize)
  else
    -- `cursor.next` is set by the call itself (`p + value_fixed`); its value before is not read.
    match decWalk D m e (valueFuel D) D.root ⟨v, v, formTop⟩ count ⟨start, 0, []⟩ with
    | .error c => .error c
    | .ok st =>
      if n.kind = kindByteList ∨ n.kind = kindBitList then .ok (st, st.next - v)
      else if st.pos ≠ e then .error Status.TRAILING_BYTES else .ok (st, st.next - v)

/-- `ssz_deserialize_size` for the `ByteList` bytes of `count` at `start`: `scratch`
first, then the measure pass; the size. -/
def deserializeSizeWalk (D : Descriptor) (m : Memory) (start count scratchSize : Nat) : Except Nat Nat :=
  if scratchSize < (nodeRec D D.root).scratch then .error Status.BUFFER_TOO_SMALL
  else (deTopWalk D m 0 start count).map (·.2)

/-- `ssz_deserialize` into the value at `v` whose `size` field is `valueSize`: on
acceptance the size, the zero fill (address and length), and the stores of the write
pass in order. -/
structure DeserializeRun where
  size : Nat
  zeroFrom : Nat
  zeroLen : Nat
  writes : List (Nat × ByteArray)

def deserializeWalk (D : Descriptor) (m : Memory) (v valueSize start count scratchSize : Nat) :
    Except Nat DeserializeRun :=
  if scratchSize < (nodeRec D D.root).scratch then .error Status.BUFFER_TOO_SMALL
  else
    match deTopWalk D m 0 start count with
    | .error c => .error c
    | .ok (_, size) =>
      let fixed := (nodeRec D D.root).sszSize ≠ 0
      if ¬fixed ∧ valueSize < size then .error Status.BUFFER_TOO_SMALL
      else
        let zeroFrom := if fixed then v else v + 8
        match deTopWalk D m v start count with
        | .error c => .error c
        | .ok (st, _) => .ok ⟨size, zeroFrom, v + size - zeroFrom, st.writes⟩

end Ssz.Reference
