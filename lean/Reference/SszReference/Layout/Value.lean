import SszReference.Layout.Descriptor
import SszReference.Layout.Buffers
import EthLib.Serialization.Ssz.Codec.Deserialize

/-!
Byte layout of `Value` (serialization.md, Type `Value`; ARCHITECTURE.md
section 6) and the abstraction relation from value bytes to an EthLib `Value`.

`readTop` reads the caller's value of a node. It returns `none` exactly when a
rule of a valid `Value` fails, so a valid value is one that `readTop` reads.
It ignores padding bytes and the unused room of parts, as section 8 requires
of value comparison.

The forms of serialization.md, Type `Slot`:
- in-place storage `p` inside the value at `b` (`SSZ_FORM_PLACE`);
- a value with a size header at `p` (`SSZ_FORM_NESTED`, or `SSZ_FORM_TOP` for
  a variable-size type);
- the caller's fixed-size value: its in-place storage (`SSZ_FORM_TOP`).

Each reader takes `fuel`; every call to a reader of a deeper level spends one unit,
and the number of elements never does. A valid descriptor has at most 12 levels of
nested types, so `valueFuel` is ample.
-/
namespace Ssz.Layout

open Crypto.Baseline EthLib.Serialization.Ssz

/-- Bits `0 ≤ i < n` of packed bytes, as EthLib unpacks them. -/
def bitsOf (data : ByteArray) (n : Nat) : Array Bool := unpackBits data n

/-- The bits above bit `n` in the last of `ceil(n / 8)` bytes are zero. -/
def paddingClear (data : ByteArray) (n : Nat) : Bool :=
  n % 8 == 0 || (data[(n + 7) / 8 - 1]?.getD 0) >>> (UInt8.ofNat (n % 8)) == 0

/-- The variable-size fields of a container, as (field number, part offset, count). -/
abbrev PartList := List (Nat × Nat × Nat)

/-- Part offsets: multiples of 8, the first at or after `fixedEnd`, nondecreasing,
the last at most `size`. Returns each part with its capacity. -/
def partCapacities (fixedEnd size : Nat) (parts : PartList) : Option (List (Nat × Nat × Nat × Nat)) :=
  let offsets := parts.map fun (_, off, _) => off
  let ends := (offsets.drop 1) ++ [size]
  if parts.all (fun (_, off, _) => off % 8 == 0) &&
      (offsets.head?.map fun o => decide (fixedEnd ≤ o)).getD true &&
      (List.zipWith (fun o e => decide (o ≤ e)) offsets ends).all id then
    some (List.zipWith (fun (k, off, cnt) e => (k, off, cnt, e - off)) parts ends)
  else none

/-- `cnt` consecutive values from `a`, within `cap` bytes, each read by `rd` at its
start and remaining capacity; `rd` returns the value and its size. The count spends
no fuel. -/
def seqLoop (rd : Nat → Nat → Option (Value × Nat)) : Nat → Nat → Nat → Option (List Value)
  | _, _, 0 => some []
  | a, cap, cnt + 1 => do
    let (v, s) ← rd a cap
    let rest ← seqLoop rd (a + s) (cap - s) cnt
    pure (v :: rest)

mutual

/-- The value of fixed-size node `i` in its in-place storage at `p`. -/
def readFixed (D : Descriptor) (m : Memory) : Nat → Nat → Nat → Option Value
  | 0, _, _ => none
  | fuel + 1, i, p => do
    let n ← D.node? i
    if n.sszSize = 0 then none
    else if n.kind = kindUint then pure (.uint (readLE m p n.length))
    else if n.kind = kindBoolean then
      let b := byteAt m p
      if b = 0 then pure (.bool false) else if b = 1 then pure (.bool true) else none
    else if n.kind = kindByteVector then pure (.bytes (bytesAt m p n.length))
    else if n.kind = kindBitVector then
      let data := bytesAt m p ((n.length + 7) / 8)
      if paddingClear data n.length then pure (.bits (bitsOf data n.length)) else none
    else if n.kind = kindVector then
      let e ← D.node? n.element
      let vs ← (List.range n.length).mapM fun k => readFixed D m fuel n.element (p + k * e.memSize)
      pure (.seq vs)
    else if n.kind = kindContainer then
      let fs ← D.fieldsOf n
      let vs ← fs.mapM fun f => readFixed D m fuel f.node (p + f.memOffset)
      pure (.seq vs)
    else none

/-- The value of variable-size node `i` whose entries are a part at `a` of
`cap` bytes, with entry count `cnt`. -/
def readPart (D : Descriptor) (m : Memory) : Nat → Nat → Nat → Nat → Nat → Option Value
  | 0, _, _, _, _ => none
  | fuel + 1, i, a, cap, cnt => do
    let n ← D.node? i
    if n.sszSize ≠ 0 then none
    else if n.kind = kindByteList then
      if cnt ≤ n.length ∧ cnt ≤ cap then pure (.bytes (bytesAt m a cnt)) else none
    else if n.kind = kindBitList then
      let data := bytesAt m a ((cnt + 7) / 8)
      if cnt ≤ n.length ∧ (cnt + 7) / 8 ≤ cap ∧ paddingClear data cnt = true then
        pure (.bits (bitsOf data cnt))
      else none
    else if n.kind = kindList ∨ n.kind = kindVector then
      let e ← D.node? n.element
      if n.kind = kindList ∧ ¬cnt ≤ n.length then none
      else if n.kind = kindVector ∧ cnt ≠ n.length then none
      else if e.sszSize ≠ 0 then
        if cnt * e.memSize ≤ cap then
          let vs ← (List.range cnt).mapM fun k => readFixed D m fuel n.element (a + k * e.memSize)
          pure (.seq vs)
        else none
      else
        let vs ← readNestedSeq D m fuel n.element a cap cnt
        pure (.seq vs)
    else if n.kind = kindContainer then
      if cnt = 1 then
        let (v, _) ← readNested D m fuel i a cap
        pure v
      else none
    else none

/-- `cnt` consecutive nested values of node `e` from `a`, within `cap` bytes. -/
def readNestedSeq (D : Descriptor) (m : Memory) : Nat → Nat → Nat → Nat → Nat → Option (List Value)
  | 0, _, _, _, _ => none
  | fuel + 1, e, a, cap, cnt =>
    seqLoop (fun a cap => readNested D m fuel e a cap) a cap cnt

/-- A nested value of variable-size node `i` at `v`, within `cap` bytes: its size
header is a multiple of 8, at least `value_fixed` and at most `cap`. Returns the
value and its size. -/
def readNested (D : Descriptor) (m : Memory) : Nat → Nat → Nat → Nat → Option (Value × Nat)
  | 0, _, _, _ => none
  | fuel + 1, i, v, cap => do
    let n ← D.node? i
    let s := u64At m v
    if s % 8 = 0 ∧ n.valueFixed ≤ s ∧ s ≤ cap then
      let val ← readVar D m fuel i v s
      pure (val, s)
    else none

/-- A value of variable-size node `i` with its size header at `v` and total size `s`. -/
def readVar (D : Descriptor) (m : Memory) : Nat → Nat → Nat → Nat → Option Value
  | 0, _, _, _ => none
  | fuel + 1, i, v, s => do
    let n ← D.node? i
    if n.sszSize ≠ 0 then none
    else if n.kind = kindContainer then
      let fs ← D.fieldsOf n
      let numbered := (List.range fs.length).zip fs
      let parts : PartList ← numbered.filterMapM fun (k, f) => do
        let c ← D.node? f.node
        if c.sszSize = 0 then
          pure (some (k, partOffset m (v + f.memOffset), partCount m (v + f.memOffset)))
        else pure none
      let caps ← partCapacities n.valueFixed s parts
      let vs ← numbered.mapM fun (k, f) => do
        let c ← D.node? f.node
        if c.sszSize ≠ 0 then readFixed D m fuel f.node (v + f.memOffset)
        else
          let (_, off, cnt, cap) ← caps.find? fun (j, _, _, _) => j = k
          readPart D m fuel f.node (v + off) cap cnt
      pure (.seq vs)
    else
      let off := partOffset m (v + 8)
      let cnt := partCount m (v + 8)
      if off % 8 = 0 ∧ n.valueFixed ≤ off ∧ off ≤ s then readPart D m fuel i (v + off) (s - off) cnt
      else none

end

theorem readNestedSeq_zero (D : Descriptor) (m : Memory) (f e a cap : Nat) :
    readNestedSeq D m (f + 1) e a cap 0 = some [] := by
  rw [readNestedSeq]; rfl

theorem readNestedSeq_succ (D : Descriptor) (m : Memory) (f e a cap cnt : Nat) :
    readNestedSeq D m (f + 1) e a cap (cnt + 1) = (do
      let (v, s) ← readNested D m f e a cap
      let rest ← readNestedSeq D m (f + 1) e (a + s) (cap - s) cnt
      pure (v :: rest)) := by
  simp only [readNestedSeq, seqLoop]

/-- Fuel for every reader of a valid descriptor's values. -/
def valueFuel (D : Descriptor) : Nat := 4 * D.nodesCount + 8

/-- The caller's value of node `i` at `v` (`SSZ_FORM_TOP`): in-place storage for a
fixed-size type, else a value whose size header is its total buffer size. -/
def readTop (D : Descriptor) (m : Memory) (i v : Nat) : Option Value :=
  match D.node? i with
  | none => none
  | some n =>
    if n.sszSize ≠ 0 then readFixed D m (valueFuel D) i v
    else
      let s := u64At m v
      if n.valueFixed ≤ s then readVar D m (valueFuel D) i v s else none

/-- The accessible extent of the caller's value of node `i` at `v`: `mem_size` for a
fixed-size type, else its size header. -/
def topExtent (D : Descriptor) (m : Memory) (i v : Nat) : Nat :=
  match D.node? i with
  | none => 0
  | some n => if n.sszSize ≠ 0 then n.memSize else u64At m v

/-- A valid `Value` of the descriptor's root type at `v`, read as `value`. Its extent
ends strictly below 2^64, so every address computed for it is a u64. -/
def ValueValid (m : Memory) (d v : Nat) (value : Value) : Prop :=
  let D := descriptorAt m d
  v % 8 = 0 ∧ v + topExtent D m D.root v < 2 ^ 64 ∧ readTop D m D.root v = some value

/-- The bytes of the caller's value. -/
def valueBytes (m : Memory) (d v : Nat) (p : Address) : Prop :=
  let D := descriptorAt m d
  Within v (topExtent D m D.root v) p

/-- The EthLib value of the caller's value, when it is valid. -/
def valueOf (m : Memory) (d v : Nat) : Option Value :=
  let D := descriptorAt m d
  readTop D m D.root v

end Ssz.Layout
