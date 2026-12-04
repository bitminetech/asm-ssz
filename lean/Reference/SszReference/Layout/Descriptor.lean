import SszReference.Layout.Memory
import EthLib.Serialization.Ssz.Type.Valid
import EthLib.Serialization.Ssz.Merkle.Merkleize
import SszReference.Layout.Buffers
import SszReference.Progressive.ActiveFields

/-!
Byte layout of `TypeDescriptor`, `TypeNode` and `TypeField`
(serialization.md, include/ssz.inc), its well-formedness, and the
abstraction relation from descriptor bytes to an EthLib `Desc`.

A valid descriptor is one that the descriptor builder
(tests/generator/descriptor.py) writes: every stored number equals the number
the builder computes. `Builder` restates those computations.

A progressive node (LIST, BIT_LIST or CONTAINER with `chunks` = `chunksSpine`) maps to
EthLib's `progressiveList`, `progressiveBitList` and `progressiveContainer`; the layout
position of a container field is bits 8 and up of its `flags`.
-/
namespace Ssz.Layout

open Crypto.Baseline EthLib.Serialization.Ssz

/-! ## Records -/

structure TypeNode where
  kind : Nat
  length : Nat
  element : Nat
  sszSize : Nat
  memSize : Nat
  memAlign : Nat
  valueFixed : Nat
  chunks : Nat
  scratch : Nat
  deriving DecidableEq, Repr, Inhabited

structure TypeField where
  node : Nat
  memOffset : Nat
  sszOffset : Nat
  flags : Nat
  deriving DecidableEq, Repr, Inhabited

def nodeStride : Nat := 72
def fieldStride : Nat := 32
def descFixed : Nat := 48

def kindUint : Nat := 1
def kindBoolean : Nat := 2
def kindByteVector : Nat := 3
def kindByteList : Nat := 4
def kindBitVector : Nat := 5
def kindBitList : Nat := 6
def kindVector : Nat := 7
def kindList : Nat := 8
def kindContainer : Nat := 9

/-- The layout position of a field of a progressive container: `flags` >> `SSZ_FIELD_POSITION_SHIFT`. -/
def TypeField.position (f : TypeField) : Nat := f.flags / 2 ^ fieldPositionShift

def nodeAt (m : Memory) (a : Nat) : TypeNode :=
  ⟨u64At m a, u64At m (a + 8), u64At m (a + 16), u64At m (a + 24), u64At m (a + 32),
    u64At m (a + 40), u64At m (a + 48), u64At m (a + 56), u64At m (a + 64)⟩

def fieldAt (m : Memory) (a : Nat) : TypeField :=
  ⟨u64At m a, u64At m (a + 8), u64At m (a + 16), u64At m (a + 24)⟩

/-- The decoded descriptor at an address. Records are read from memory on
demand, so no definition here builds an array whose length is a memory value. -/
structure Descriptor where
  mem : Memory
  base : Nat
  size : Nat
  nodesOffset : Nat
  nodesCount : Nat
  fieldsOffset : Nat
  fieldsCount : Nat
  root : Nat

instance : Inhabited Descriptor := ⟨⟨fun _ => 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

def descriptorAt (m : Memory) (d : Nat) : Descriptor :=
  let nodesOffset := u64At m (d + 8)
  let nodesCount := u64At m (d + 16)
  let fieldsOffset := u64At m (d + 24)
  let fieldsCount := u64At m (d + 32)
  { mem := m, base := d, size := u64At m d, nodesOffset, nodesCount, fieldsOffset, fieldsCount,
    root := u64At m (d + 40) }

namespace Descriptor

/-- Address of `TypeNode` number `i`, as `ctx.nodes + 72 i`. -/
def nodeAddr (D : Descriptor) (i : Nat) : Nat := D.base + D.nodesOffset + nodeStride * i

/-- Address of `TypeField` number `k`. -/
def fieldAddr (D : Descriptor) (k : Nat) : Nat := D.base + D.fieldsOffset + fieldStride * k

def node? (D : Descriptor) (i : Nat) : Option TypeNode :=
  if i < D.nodesCount then some (nodeAt D.mem (D.nodeAddr i)) else none

def field? (D : Descriptor) (k : Nat) : Option TypeField :=
  if k < D.fieldsCount then some (fieldAt D.mem (D.fieldAddr k)) else none

/-- The field records of a container node, in declaration order. -/
def fieldsOf (D : Descriptor) (n : TypeNode) : Option (List TypeField) :=
  (List.range n.length).mapM fun k => D.field? (n.element + k)

/-- The field of container node `n` whose layout position is `index`, searched as
`ssz_child_level` searches: from field record `e`, with `r` records left, the first match. -/
def findPosition (D : Descriptor) (index : Nat) : Nat → Nat → Option TypeField
  | _, 0 => none
  | e, r + 1 =>
    let f := (D.field? e).getD default
    if f.position = index then some f else D.findPosition index (e + 1) r

/-- The field of the progressive container node `n` at layout position `index`, if any. -/
def positionField (D : Descriptor) (n : TypeNode) (index : Nat) : Option TypeField :=
  D.findPosition index n.element n.length

/-- The layout position of the last field record of container node `n`, as `ssz_value_level`
reads it; the leaves of its `Level` are the positions below this one plus 1. -/
def lastPosition (D : Descriptor) (n : TypeNode) : Nat :=
  ((D.field? (n.element + n.length - 1)).getD default).position

/-- The layout positions of the fields of container node `n`, in field order
(`TypeField.position`: `flags` >> 8). -/
def positionsOf (D : Descriptor) (n : TypeNode) : List Nat :=
  ((D.fieldsOf n).getD []).map TypeField.position

def isBasicKind (k : Nat) : Bool := k == kindUint || k == kindBoolean

end Descriptor

/-! ## Abstraction to EthLib `Desc` -/

/-- Field names of an EthLib container. The descriptor has none; paths name a
field by its index, so the names are the indices, which keeps them distinct. -/
def fieldNames (count : Nat) : List String := (List.range count).map toString

/-- The EthLib type that node `i` describes. `fuel` bounds the nesting. -/
def Descriptor.desc (D : Descriptor) : Nat → Nat → Option Desc
  | 0, _ => none
  | fuel + 1, i => do
    let n ← D.node? i
    if n.kind = kindUint then pure (.uint n.length)
    else if n.kind = kindBoolean then pure .bool
    else if n.kind = kindByteVector then pure (.byteVector n.length)
    else if n.kind = kindByteList then pure (.byteList n.length)
    else if n.kind = kindBitVector then pure (.bitVector n.length)
    else if n.kind = kindBitList then
      if n.chunks = chunksSpine then pure (.progressiveBitList none) else pure (.bitList n.length)
    else if n.kind = kindVector then
      let e ← D.desc fuel n.element
      pure (.vector e n.length)
    else if n.kind = kindList then
      let e ← D.desc fuel n.element
      if n.chunks = chunksSpine then pure (.progressiveList e none) else pure (.list e n.length)
    else if n.kind = kindContainer then
      let fs ← D.fieldsOf n
      let ds ← fs.mapM fun f => D.desc fuel f.node
      if n.chunks = chunksSpine then
        pure (.progressiveContainer (Ssz.Reference.activeBits (fs.map TypeField.position))
          (fieldNames n.length) ds)
      else pure (.container (fieldNames n.length) ds)
    else none

/-- Enough fuel for every node of a valid descriptor: a child has a higher index. -/
def Descriptor.fuel (D : Descriptor) : Nat := D.nodesCount + 1

/-- The EthLib type of node `i`. -/
def Descriptor.descOf (D : Descriptor) (i : Nat) : Option Desc := D.desc D.fuel i

/-- The EthLib type that the descriptor describes. -/
def Descriptor.rootDesc (D : Descriptor) : Option Desc := D.descOf D.root

/-- The tree depth of a progressive node is `SSZ_DEPTH_SPINE`. -/
theorem depthFor_chunksSpine : depthFor chunksSpine = depthSpine := by
  have hc : chunksSpine = 2 ^ 64 - 1 := rfl
  have h1 := le_two_pow_depthFor chunksSpine
  have h2 : depthFor chunksSpine ≤ 64 := depthFor_le_of_le_two_pow (by rw [hc]; omega)
  generalize depthFor chunksSpine = d at h1 h2 ⊢
  rw [hc] at h1
  have h3 : 64 ≤ d := Nat.le_of_not_lt fun h => by
    have : 2 ^ d ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  unfold depthSpine; omega

/-! ## What the builder computes (tests/generator/descriptor.py) -/

namespace Builder

def roundUp (a b : Nat) : Nat := (a + b - 1) / b * b
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- The numbers the builder computes for one type, and the field records of a container. -/
structure Info where
  ssz : Nat
  mem : Nat
  align : Nat
  valueFixed : Nat
  chunks : Nat
  work : Nat
  levels : Nat
  fields : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

def levelSize : Nat := 96
def scratchWork : Nat := 256
def maxLevels : Nat := 12

/-- `work_bytes`: the work area of `ssz_level_root` for a type. -/
def work (chunks : Nat) (childWorks : List Nat) : Nat :=
  8 + 32 * (depthFor chunks + 2) +
    (if childWorks.isEmpty then 0 else 8 + levelSize + childWorks.foldl max 0)

/-- The container field loop of `build_nodes`: memory offset, SSZ offset and flag of
each field, then the end of the fixed fields, the SSZ size and the largest alignment. -/
def containerFields (isVariable : Bool) (infos : List Info) :
    List (Nat × Nat × Nat) × Nat × Nat × Nat :=
  let step := fun (acc : List (Nat × Nat × Nat) × Nat × Nat × Nat) (f : Info) =>
    let (records, at_, sszAt, largest) := acc
    let at' := roundUp at_ f.align
    (records ++ [(at', sszAt, if f.ssz = 0 then 1 else 0)], at' + f.mem,
      sszAt + (if f.ssz = 0 then 4 else f.ssz), max largest f.align)
  infos.foldl step ([], if isVariable then 8 else 0, 0, 1)

/-- The field records of a progressive container: each flag gets its layout position in bits 8 and up. -/
def placeFlags (records : List (Nat × Nat × Nat)) (ps : List Nat) : List (Nat × Nat × Nat) :=
  List.zipWith (fun (r : Nat × Nat × Nat) p => (r.1, r.2.1, r.2.2 + 2 ^ fieldPositionShift * p)) records ps

def finish (ssz mem align chunks : Nat) (valueFixed : Option Nat) (childWorks : List Nat)
    (childLevels : List Nat) (fields : List (Nat × Nat × Nat)) : Info :=
  { ssz, mem, align, chunks, fields
    valueFixed := valueFixed.getD (if ssz ≠ 0 then mem else 24)
    work := work chunks childWorks
    levels := 1 + childLevels.foldl max 0 }

/-- The builder's numbers for node `i`, or none when the node is outside the scope. -/
def info (D : Descriptor) : Nat → Nat → Option Info
  | 0, _ => none
  | fuel + 1, i => do
    let n ← D.node? i
    if n.kind = kindBoolean then pure (finish 1 1 1 1 none [] [] [])
    else if n.kind = kindUint then
      if n.length ∈ [1, 4, 8, 32] then pure (finish n.length n.length (min n.length 8) 1 none [] [] [])
      else none
    else if n.kind = kindByteVector then
      pure (finish n.length n.length 1 (ceilDiv n.length 32) none [] [] [])
    else if n.kind = kindByteList then
      pure (finish 0 16 8 (ceilDiv n.length 32) none [] [] [])
    else if n.kind = kindBitVector then
      let w := ceilDiv n.length 8
      pure (finish w w 1 (ceilDiv n.length 256) none [] [] [])
    else if n.kind = kindBitList then
      pure (finish 0 16 8 (if n.chunks = chunksSpine then chunksSpine else ceilDiv n.length 256)
        none [] [] [])
    else if n.kind = kindVector ∨ n.kind = kindList then
      let en ← D.node? n.element
      let e ← info D fuel n.element
      let basic := Descriptor.isBasicKind en.kind
      let chunks :=
        if n.kind = kindList ∧ n.chunks = chunksSpine then chunksSpine
        else if basic then ceilDiv (n.length * e.ssz) 32 else n.length
      let works := if basic then [] else [e.work]
      if n.kind = kindVector ∧ e.ssz ≠ 0 then
        pure (finish (n.length * e.ssz) (n.length * e.mem) e.align chunks none works [e.levels] [])
      else pure (finish 0 16 8 chunks none works [e.levels] [])
    else if n.kind = kindContainer then
      let fs ← D.fieldsOf n
      if fs.isEmpty then none else
      let infos ← fs.mapM fun f => info D fuel f.node
      let isVariable := infos.any fun f => f.ssz = 0
      let (records, at_, sszAt, largest) := containerFields isVariable infos
      let works := infos.map (·.work)
      let levels := infos.map (·.levels)
      -- A progressive container: the leaf count is `chunksSpine` and each flag carries the
      -- layout position that the field record holds.
      let chunks := if n.chunks = chunksSpine then chunksSpine else fs.length
      let records := if n.chunks = chunksSpine then placeFlags records (fs.map TypeField.position) else records
      if isVariable then
        pure (finish 0 16 8 chunks (some (roundUp at_ 8)) works levels records)
      else pure (finish sszAt (roundUp at_ largest) largest chunks none works levels records)
    else none

end Builder

/-! ## Well-formedness (serialization.md, Type `TypeDescriptor`) -/

/-- The layout positions of a progressive container's fields: strictly rising, below 256. -/
def PositionsValid (ps : List Nat) : Prop := ps.Pairwise (· < ·) ∧ ∀ p ∈ ps, p < 256

/-- Node `i` holds exactly what the builder writes for it. -/
def Descriptor.NodeValid (D : Descriptor) (i : Nat) : Prop :=
  ∃ n info, D.node? i = some n ∧ Builder.info D D.fuel i = some info ∧
    n.sszSize = info.ssz ∧ n.memSize = info.mem ∧ n.memAlign = info.align ∧
    n.valueFixed = info.valueFixed ∧ n.chunks = info.chunks ∧
    n.scratch = Builder.scratchWork + info.work ∧
    -- A type has a lower node index than every type inside it.
    ((n.kind = kindVector ∨ n.kind = kindList) → i < n.element ∧ n.element < D.nodesCount) ∧
    (n.kind = kindContainer →
      n.element + n.length ≤ D.fieldsCount ∧
      ∃ fs, D.fieldsOf n = some fs ∧
        (∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount) ∧
        fs.map (fun f => (f.memOffset, f.sszOffset, f.flags)) = info.fields) ∧
    -- A progressive node: the shape of EIP-7916 and EIP-7495, as the builder writes it.
    (n.chunks = chunksSpine →
      (n.kind = kindList ∧ n.length = 2 ^ 64 - 1) ∨ (n.kind = kindBitList ∧ n.length = 2 ^ 64 - 8) ∨
        n.kind = kindContainer) ∧
    -- Any other node has at most 2^63 chunks, so its depth is at most 63.
    (n.chunks ≠ chunksSpine → n.chunks ≤ 2 ^ 63) ∧
    -- Layout positions rise strictly and stay below 256.
    (n.kind = kindContainer → n.chunks = chunksSpine →
      ∀ fs, D.fieldsOf n = some fs → PositionsValid (fs.map TypeField.position))


/-! ## Facts about the progressive container fields -/

namespace Descriptor

/-- The search of `ssz_child_level` for the field at a layout position (`findPosition`):
when it finds a field, that field is record `e + k` for the first `k` below `r` whose
position is `index`. -/
theorem findPosition_some (D : Descriptor) (index : Nat) :
    ∀ r e f, D.findPosition index e r = some f →
      ∃ k, k < r ∧ f = (D.field? (e + k)).getD default ∧ f.position = index ∧
        ∀ j, j < k → ((D.field? (e + j)).getD default).position ≠ index := by
  intro r
  induction r with
  | zero => intro e f h; simp [findPosition] at h
  | succ r ih =>
    intro e f h
    unfold findPosition at h
    by_cases hp : ((D.field? e).getD default).position = index
    · simp only [hp, if_true, Option.some.injEq] at h
      subst h
      exact ⟨0, by omega, by simp, hp, fun j hj => by omega⟩
    · simp only [hp, if_false] at h
      obtain ⟨k, hk, hf, hpos, hbefore⟩ := ih (e + 1) f h
      refine ⟨k + 1, by omega, by rw [show e + (k + 1) = e + 1 + k by omega]; exact hf, hpos, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hp
      | succ j =>
        have := hbefore j (by omega)
        rwa [show e + (j + 1) = e + 1 + j by omega]

/-- The search finds nothing exactly when no record of the container has the position. -/
theorem findPosition_none (D : Descriptor) (index : Nat) :
    ∀ r e, D.findPosition index e r = none ↔
      ∀ k, k < r → ((D.field? (e + k)).getD default).position ≠ index := by
  intro r
  induction r with
  | zero => intro e; simp [findPosition]
  | succ r ih =>
    intro e
    unfold findPosition
    by_cases hp : ((D.field? e).getD default).position = index
    · simp only [hp, if_true]
      constructor
      · intro h; cases h
      · intro h; exact absurd hp (by simpa using h 0 (by omega))
    · simp only [hp, if_false]
      rw [ih (e + 1)]
      constructor
      · intro h k hk
        cases k with
        | zero => simpa using hp
        | succ k => rw [show e + (k + 1) = e + 1 + k by omega]; exact h k (by omega)
      · intro h k hk
        rw [show e + 1 + k = e + (k + 1) by omega]; exact h (k + 1) (by omega)

/-- A valid container node has at least one field, and its fields lie inside the field table. -/
theorem NodeValid.container_fields {D : Descriptor} {i : Nat} (hv : D.NodeValid i) {n : TypeNode}
    (hn : D.node? i = some n) (hk : n.kind = kindContainer) :
    0 < n.length ∧ n.element + n.length ≤ D.fieldsCount := by
  obtain ⟨n', info, hn', hinfo, _, _, _, _, _, _, _, hcont, _⟩ := hv
  rw [hn] at hn'; cases hn'
  obtain ⟨hle, _⟩ := hcont hk
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hle⟩
  have hfs0 : D.fieldsOf n = some [] := by simp [Descriptor.fieldsOf, h0]
  have h : Builder.info D (D.nodesCount + 1) i = none := by
    simp [Builder.info, hn, hk, kindContainer, kindBoolean, kindUint, kindByteVector, kindByteList,
      kindBitVector, kindBitList, kindVector, kindList, hfs0]
  rw [show D.fuel = D.nodesCount + 1 from rfl, h] at hinfo
  cases hinfo

/-- The layout positions of a progressive container's fields: strictly rising, below 256
(`PositionsValid`, from `NodeValid`). -/
theorem NodeValid.positions {D : Descriptor} {i : Nat} (hv : D.NodeValid i) {n : TypeNode}
    (hn : D.node? i = some n) (hk : n.kind = kindContainer) (hs : n.chunks = chunksSpine)
    {fs : List TypeField} (hfs : D.fieldsOf n = some fs) :
    PositionsValid (fs.map TypeField.position) := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hv
  rw [hn] at hn'; cases hn'
  exact hpos hk hs fs hfs

end Descriptor

/-- No `Vector` node has length 0. ssz-specs v0.1.0 refuses an empty vector
(`VECTOR_EMPTY`), and the descriptor builder never writes one. -/
def Descriptor.NoEmptyVector (D : Descriptor) : Prop :=
  ∀ i, i < D.nodesCount → ∀ n, D.node? i = some n → n.kind = kindVector → n.length ≠ 0

/-- No `BitVector` or `BitList` node has `length` above 2^64 − 8 (serialization.md, Type
`TypeNode`, Rules), so the byte count `(length + 7) / 8` of its bits is computed
without wrapping. The descriptor builder refuses such a type. -/
def Descriptor.BitLengthFits (D : Descriptor) : Prop :=
  ∀ i n, D.node? i = some n → (n.kind = kindBitVector ∨ n.kind = kindBitList) → n.length ≤ 2 ^ 64 - 8

/-- A valid `TypeDescriptor` at `d`: the layout rules of serialization.md, every
node as the builder writes it, at most 12 levels of nested types, an EthLib
type that EthLib accepts as a legal declaration (`wellFormed`: it holds no
`ByteVector` or `BitVector` of length 0), no empty vector node, and no bit
vector or bit list longer than 2^64 − 8. -/
def DescriptorValid (m : Memory) (d : Nat) : Prop :=
  let D := descriptorAt m d
  d % 8 = 0 ∧ Fits d D.size ∧
  descFixed ≤ D.nodesOffset ∧ D.nodesOffset % 8 = 0 ∧
  D.nodesOffset + nodeStride * D.nodesCount ≤ D.fieldsOffset ∧ D.fieldsOffset % 8 = 0 ∧
  D.fieldsOffset + fieldStride * D.fieldsCount ≤ D.size ∧
  D.root < D.nodesCount ∧
  (∀ i, i < D.nodesCount → D.NodeValid i) ∧
  (∃ info, Builder.info D D.fuel D.root = some info ∧ info.levels ≤ Builder.maxLevels) ∧
  (∃ desc, D.rootDesc = some desc ∧ desc.wellFormed = .ok ()) ∧
  D.NoEmptyVector ∧ D.BitLengthFits

/-- The bytes of the descriptor, which every function only reads. -/
def descriptorBytes (m : Memory) (d : Nat) (p : Address) : Prop :=
  Within d (descriptorAt m d).size p

/-- The root `TypeNode` of the descriptor at `d`. -/
def rootNode (m : Memory) (d : Nat) : TypeNode :=
  ((descriptorAt m d).node? (descriptorAt m d).root).getD default

end Ssz.Layout
