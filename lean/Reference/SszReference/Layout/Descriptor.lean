import SszReference.Layout.Memory
import EthLib.Serialization.Ssz.Type.Valid
import EthLib.Serialization.Ssz.Merkle.Merkleize

/-!
Byte layout of `TypeDescriptor`, `TypeNode` and `TypeField`
(serialization.md, include/ssz.inc), its well-formedness, and the
abstraction relation from descriptor bytes to an EthLib `Desc`.

A valid descriptor is one that the descriptor builder
(tests/generator/descriptor.py) writes: every stored number equals the number
the builder computes. `Builder` restates those computations.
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
    else if n.kind = kindBitList then pure (.bitList n.length)
    else if n.kind = kindVector then
      let e ← D.desc fuel n.element
      pure (.vector e n.length)
    else if n.kind = kindList then
      let e ← D.desc fuel n.element
      pure (.list e n.length)
    else if n.kind = kindContainer then
      let fs ← D.fieldsOf n
      let ds ← fs.mapM fun f => D.desc fuel f.node
      pure (.container (fieldNames n.length) ds)
    else none

/-- Enough fuel for every node of a valid descriptor: a child has a higher index. -/
def Descriptor.fuel (D : Descriptor) : Nat := D.nodesCount + 1

/-- The EthLib type of node `i`. -/
def Descriptor.descOf (D : Descriptor) (i : Nat) : Option Desc := D.desc D.fuel i

/-- The EthLib type that the descriptor describes. -/
def Descriptor.rootDesc (D : Descriptor) : Option Desc := D.descOf D.root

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
      pure (finish 0 16 8 (ceilDiv n.length 256) none [] [] [])
    else if n.kind = kindVector ∨ n.kind = kindList then
      let en ← D.node? n.element
      let e ← info D fuel n.element
      let basic := Descriptor.isBasicKind en.kind
      let chunks := if basic then ceilDiv (n.length * e.ssz) 32 else n.length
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
      if isVariable then
        pure (finish 0 16 8 fs.length (some (roundUp at_ 8)) works levels records)
      else pure (finish sszAt (roundUp at_ largest) largest fs.length none works levels records)
    else none

end Builder

/-! ## Well-formedness (serialization.md, Type `TypeDescriptor`) -/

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
        fs.map (fun f => (f.memOffset, f.sszOffset, f.flags)) = info.fields)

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
