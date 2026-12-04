import SszReference.Layout.Value
import SszReference.Layout.Ctx
import SszReference.Reference.HashPair
import SszReference.Reference.SubtreeWith
import SszReference.Progressive.ActiveFields

/-!
Local references of the L0 merkleization helpers, written from their
requirements in merkleization.md: `ssz_value_level`, `ssz_child_level`,
`ssz_level_leaf`, `ssz_subtree_root` and `ssz_level_root`.

A `Level` names memory: its `a` and `b` fields are addresses. These references
read the value through the memory at entry; none of the helpers changes the
value, so one memory serves the whole recursion.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- The `Level` of packed data at `addr`, `len` bytes long. -/
def packedLevel (depth addr len mixin length : Nat) : Level :=
  ⟨modePacked, (len + 31) / 32, addr, len, 0, depth, mixin, length, 0, 0⟩

/-- The `Level` of the leaves of `count` elements of node `e`, from `start`. Basic
elements pack into chunks; fixed-size composite elements are roots of in-place
values; variable-size elements are roots of nested values. -/
def elementsLevel (D : Descriptor) (depth e start count mixin length : Nat) : Level :=
  let en := (D.node? e).getD default
  if en.sszSize ≠ 0 ∧ Descriptor.isBasicKind en.kind then
    packedLevel depth start (count * en.sszSize) mixin length
  else if en.sszSize ≠ 0 then
    ⟨modeFixed, count, D.nodeAddr e, start, en.memSize, depth, mixin, length, 0, 0⟩
  else ⟨modeVariable, count, D.nodeAddr e, start, 0, depth, mixin, length, 0, start⟩

/-- The `Level` of a container value at `start`: one leaf per field, or, for a progressive
container, one leaf per layout position up to the last field's, mixing in the active fields word. -/
def fieldsLevel (D : Descriptor) (depth i start : Nat) : Level :=
  let n := (D.node? i).getD default
  if n.chunks = chunksSpine then
    ⟨modePositions, D.lastPosition n + 1, D.nodeAddr i, start, 0, depth, mixinActiveFields, 0, 0, 0⟩
  else ⟨modeFields, n.length, D.nodeAddr i, start, 0, depth, 0, 0, 0, 0⟩

/-- The `Level` of variable-size node `i` whose entries are the part at `part`
with `count` entries. -/
def partLevel (D : Descriptor) (depth i part count : Nat) : Level :=
  let n := (D.node? i).getD default
  if n.kind = kindContainer then fieldsLevel D depth i part
  else if n.kind = kindByteList then packedLevel depth part count 1 count
  else if n.kind = kindBitList then packedLevel depth part ((count + 7) / 8) 1 count
  else if n.kind = kindList then elementsLevel D depth n.element part count 1 count
  else elementsLevel D depth n.element part count 0 0

/-- Reference of `ssz_value_level`: the `Level` of the value of node `i` in the slot.
`depth` is ceil(log2(`chunks`)) of the node, as EthLib's `depthFor` gives it. -/
def valueLevel (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : Level :=
  let n := (D.node? i).getD default
  let depth := depthFor n.chunks
  if s.form ≠ formPlace then
    -- A value of a variable-size type at `p`.
    if n.kind = kindContainer then fieldsLevel D depth i s.p
    else partLevel D depth i (s.p + partOffset m (s.p + 8)) (partCount m (s.p + 8))
  else if n.sszSize ≠ 0 then
    -- In-place storage of a fixed-size type.
    if n.kind = kindContainer then fieldsLevel D depth i s.p
    else if n.kind = kindVector then elementsLevel D depth n.element s.p n.length 0 0
    else packedLevel depth s.p n.sszSize 0 0
  else
    -- A `PartRef` at `p`, its offset from `b`.
    partLevel D depth i (s.b + partOffset m s.p) (partCount m s.p)

/-- The address of nested value `k` of a part from `start`, stepping by size headers. -/
def walkFrom (m : Memory) : Nat → Nat → Nat
  | 0, v => v
  | k + 1, v => walkFrom m k (v + u64At m v)

/-- Reference of `ssz_child_level`: the child `Level` of leaf `index`, and the walk
fields that `level` holds after the call. Only `SSZ_MODE_VARIABLE` moves the walk.
In `SSZ_MODE_POSITIONS` the child is the field at layout position `index`; at a position with
no field (`childGap`) the function gives `SSZ_PATH_INTO_GAP` and writes no child, and the
`Level` here is `emptyLevel`. -/
def childLevel (D : Descriptor) (m : Memory) (L : Level) (index : Nat) : Level × Nat × Nat :=
  if L.mode = modeFixed then
    let p := L.b + index * L.c
    (valueLevel D m (D.nodeIndex L.a) ⟨p, p, formPlace⟩, L.walkI, L.walkV)
  else if L.mode = modeVariable then
    let (i0, v0) := if L.walkI ≤ index then (L.walkI, L.walkV) else (0, L.b)
    let v := walkFrom m (index - i0) v0
    (valueLevel D m (D.nodeIndex L.a) ⟨v, v, formNested⟩, index, v)
  else if L.mode = modePositions then
    let n := (D.node? (D.nodeIndex L.a)).getD default
    match D.positionField n index with
    | some f => (valueLevel D m f.node ⟨L.b + f.memOffset, L.b, formPlace⟩, L.walkI, L.walkV)
    | none => (emptyLevel, L.walkI, L.walkV)
  else
    let n := (D.node? (D.nodeIndex L.a)).getD default
    let f := (D.field? (n.element + index)).getD default
    (valueLevel D m f.node ⟨L.b + f.memOffset, L.b, formPlace⟩, L.walkI, L.walkV)

/-- `ssz_child_level` finds no field for leaf `index` of `L`: `SSZ_MODE_POSITIONS`, and no
field at that layout position. The leaf is then 32 zero bytes. -/
def childGap (D : Descriptor) (L : Level) (index : Nat) : Bool :=
  L.mode == modePositions && (D.positionField ((D.node? (D.nodeIndex L.a)).getD default) index).isNone

/-- Leaf `index` of packed data: the 32 bytes at 32 × `index`, zero past the data. -/
def packedChunk (m : Memory) (L : Level) (index : Nat) : ByteArray :=
  let start := 32 * index
  let have_ := min 32 (L.b - start)
  bytesAt m (L.a + start) have_ ++ ⟨Array.replicate (32 - have_) 0⟩

/-- Reference of `ssz_level_root`, with nesting `fuel`: the leaves merkleized into a tree of
depth `level.depth`, or, when `level.depth` is `SSZ_DEPTH_SPINE`, onto the progressive spine
from level 0 (`spineWith`); then `level.length` mixed in when `level.mixin` is 1, or the active
fields word of the container `level.a` when it is 2. A leaf at a gap is 32 zero bytes. -/
def levelRoot (D : Descriptor) (m : Memory) : Nat → Level → ByteArray
  | 0, _ => .empty
  | fuel + 1, L =>
    let leaf := fun k =>
      if L.mode = modePacked then packedChunk m L k
      else if childGap D L k then zeroNode
      else levelRoot D m fuel (childLevel D m L k).1
    let r := if L.depth = depthSpine then spineWith leaf L.count 0 0
      else subtreeWith leaf L.count 0 L.depth
    if L.mixin = 1 then hashPair r (lengthWord L.length)
    else if L.mixin = 2 then
      hashPair r (activeWordOf (D.positionsOf ((D.node? (D.nodeIndex L.a)).getD default)))
    else r

/-- Reference of `ssz_level_leaf`. A leaf at a gap is 32 zero bytes. -/
def leafRoot (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (index : Nat) : ByteArray :=
  if L.mode = modePacked then packedChunk m L index
  else if childGap D L index then zeroNode
  else levelRoot D m fuel (childLevel D m L index).1

/-- Reference of `ssz_subtree_root`. -/
def subtreeRoot (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (lo depth : Nat) : ByteArray :=
  subtreeWith (leafRoot D m fuel L) L.count lo depth

/-- The data root of a level: the progressive spine from level 0 when `level.depth` is
`SSZ_DEPTH_SPINE`, else the subtree of depth `level.depth`. -/
def dataRoot (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) : ByteArray :=
  if L.depth = depthSpine then spineWith (leafRoot D m fuel L) L.count 0 0
  else subtreeRoot D m fuel L 0 L.depth

/-- `levelRoot` unfolds into `dataRoot` (`spineWith` or `subtreeRoot`), `hashPair` and
`activeWordOf`, its allowed callees. -/
theorem levelRoot_succ (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) :
    levelRoot D m (fuel + 1) L =
      if L.mixin = 1 then hashPair (dataRoot D m fuel L) (lengthWord L.length)
      else if L.mixin = 2 then
        hashPair (dataRoot D m fuel L)
          (activeWordOf (D.positionsOf ((D.node? (D.nodeIndex L.a)).getD default)))
      else dataRoot D m fuel L := by
  rfl

/-- A level that is not a spine has its subtree as data root. -/
theorem dataRoot_of_ne_spine (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level)
    (h : L.depth ≠ depthSpine) : dataRoot D m fuel L = subtreeRoot D m fuel L 0 L.depth := by
  unfold dataRoot; rw [if_neg h]

/-- A spine level has `spineWith` from level 0 as data root. -/
theorem dataRoot_of_spine (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level)
    (h : L.depth = depthSpine) : dataRoot D m fuel L = spineWith (leafRoot D m fuel L) L.count 0 0 := by
  unfold dataRoot; rw [if_pos h]

/-- The shape of `levelRoot` before progressive types: a level below `SSZ_DEPTH_SPINE` that mixes in
nothing or its length. -/
theorem levelRoot_succ_of_ne_spine (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level)
    (hd : L.depth ≠ depthSpine) (hm : L.mixin ≠ 2) :
    levelRoot D m (fuel + 1) L =
      if L.mixin = 1 then hashPair (subtreeRoot D m fuel L 0 L.depth) (lengthWord L.length)
      else subtreeRoot D m fuel L 0 L.depth := by
  rw [levelRoot_succ, dataRoot_of_ne_spine D m fuel L hd]
  by_cases h1 : L.mixin = 1
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, if_neg hm]

/-- `subtreeRoot` unfolds into `leafRoot` and `hashPair`, its allowed callees. -/
theorem subtreeRoot_succ (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (lo d : Nat) :
    subtreeRoot D m fuel L lo (d + 1) =
      if L.count ≤ lo then zeroSubtree (d + 1)
      else hashPair (subtreeRoot D m fuel L lo d) (subtreeRoot D m fuel L (lo + 2 ^ d) d) :=
  rfl

theorem subtreeRoot_zero (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (lo : Nat) :
    subtreeRoot D m fuel L lo 0 = if L.count ≤ lo then zeroSubtree 0 else leafRoot D m fuel L lo :=
  rfl

/-- `leafRoot` unfolds into `childLevel` and `levelRoot`, its allowed callees; a gap is zero. -/
theorem leafRoot_eq (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (k : Nat) :
    leafRoot D m fuel L k =
      if L.mode = modePacked then packedChunk m L k
      else if childGap D L k then zeroNode
      else levelRoot D m fuel (childLevel D m L k).1 :=
  rfl

/-- At a leaf that is not a gap, `leafRoot` is the root of the child level, as before. -/
theorem leafRoot_of_not_gap (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (k : Nat)
    (hp : L.mode ≠ modePacked) (hg : childGap D L k = false) :
    leafRoot D m fuel L k = levelRoot D m fuel (childLevel D m L k).1 := by
  rw [leafRoot_eq, if_neg hp, hg]; rfl

/-- At a gap, `leafRoot` is 32 zero bytes. -/
theorem leafRoot_of_gap (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (k : Nat)
    (hp : L.mode ≠ modePacked) (hg : childGap D L k = true) :
    leafRoot D m fuel L k = zeroNode := by
  rw [leafRoot_eq, if_neg hp, hg]; rfl

end Ssz.Reference
