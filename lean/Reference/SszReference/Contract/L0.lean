import SszReference.Contract.Common
import SszReference.Reference.Merkle
import SszReference.Progressive.Spine

/-!
Entry conditions shared by the L0 helpers.

Each L0 helper takes a `Ctx` that an L2 function filled from a valid
`TypeDescriptor`. The descriptor's address is not an argument of the helper,
so each L0 contract carries it as the ghost argument `desc`: an ISA proof
ignores it, and the caller's proof supplies the L2 entry's `type`.
-/
namespace Ssz.Contract.L0

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-- The descriptor and `Ctx` of an L0 call. -/
def Context (m : Memory) (ctx d : Nat) : Prop := DescriptorValid m d ∧ CtxFor m ctx d

/-- The value named by a slot of node `i`, when it is valid
(serialization.md, Types `Slot` and `Value`):
- `SSZ_FORM_PLACE`, fixed-size type: its in-place storage at `p`;
- `SSZ_FORM_PLACE`, variable-size type: a `PartRef` at `p`, its offset from `b`;
- `SSZ_FORM_NESTED` or `SSZ_FORM_TOP`, variable-size type: a value with its
  size header at `p`.
A fixed-size caller's value uses `SSZ_FORM_PLACE`: it has no size header. -/
def slotValue (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : Option Value :=
  match D.node? i with
  | none => none
  | some n =>
    if s.form = formPlace then
      if n.sszSize ≠ 0 then readFixed D m (valueFuel D) i s.p
      else
        let a := s.b + partOffset m s.p
        readPart D m (valueFuel D) i a (2 ^ 64 - a) (partCount m s.p)
    else if n.sszSize = 0 ∧ (s.form = formNested ∨ s.form = formTop) then
      let size := u64At m s.p
      if n.valueFixed ≤ size then readVar D m (valueFuel D) i s.p size else none
    else none

/-- Bytes of the entries of variable-size node `i` in a part at `a` with `cnt` entries. -/
def partUsed (D : Descriptor) (m : Memory) (i a cnt : Nat) : Nat :=
  let n := (D.node? i).getD default
  let e := (D.node? n.element).getD default
  if n.kind = kindByteList then cnt
  else if n.kind = kindBitList then (cnt + 7) / 8
  else if n.kind = kindContainer then u64At m a
  else if e.sszSize ≠ 0 then cnt * e.memSize
  else walkFrom m cnt a - a

/-- The bytes of the value in a slot of node `i`. -/
def slotSpan (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (p : Address) : Prop :=
  let n := (D.node? i).getD default
  if s.form = formPlace then
    if n.sszSize ≠ 0 then Within s.p n.memSize p
    else
      let a := s.b + partOffset m s.p
      Within s.p 16 p ∨ Within a (partUsed D m i a (partCount m s.p)) p
  else Within s.p (u64At m s.p) p

/-- The byte ranges of `slotSpan` lie below 2^64 without wrapping (`Region.Valid`),
and the value ends strictly below 2^64: every address computed for the value, a part
or a nested value, an empty part at the very end included, is a u64. -/
def SlotFits (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : Prop :=
  let n := (D.node? i).getD default
  if s.form = formPlace then
    if n.sszSize ≠ 0 then Fits s.p n.memSize ∧ s.p + n.memSize < 2 ^ 64
    else
      let a := s.b + partOffset m s.p
      Fits s.p 16 ∧ Fits a (partUsed D m i a (partCount m s.p)) ∧
        a + partUsed D m i a (partCount m s.p) < 2 ^ 64
  else Fits s.p (u64At m s.p) ∧ s.p + u64At m s.p < 2 ^ 64

/-- The alignment of a slot (serialization.md, Types `Value` and `PartRef`). In-place
storage of a fixed-size type starts at a multiple of its type's alignment, which may
be 1: a field at an odd `mem_offset` gives a slot at an odd address. A `PartRef`, a
nested value and the caller's value start at a multiple of 8, and so do the value
that holds a `PartRef` and the part it names. -/
def SlotAligned (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : Prop :=
  if s.form = formPlace ∧ ((D.node? i).getD default).sszSize ≠ 0 then True
  else s.p % 8 = 0 ∧ s.b % 8 = 0 ∧ (s.form = formPlace → partOffset m s.p % 8 = 0)

/-- A valid value of node `i` in the slot, within the address space. -/
def SlotValid (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : Prop :=
  i < D.nodesCount ∧ (slotValue D m i s).isSome ∧ SlotAligned D m i s ∧ SlotFits D m i s

/-- `L` is the `Level` that `ssz_value_level` wrote for the slot, with its walk
fields as `ssz_child_level` may have moved them. -/
def WalkOf (m : Memory) (written L : Level) : Prop :=
  L = written ∨
    (written.mode = modeVariable ∧
      ∃ k, k < written.count ∧ L = { written with walkI := k, walkV := walkFrom m k written.b })

/-- `L` describes the value of node `i` in slot `s`. -/
def LevelOf (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (L : Level) : Prop :=
  SlotValid D m i s ∧ WalkOf m (valueLevel D m i s) L

/-- The work area of node `i` (merkleization.md, Type `Work`; the builder's `work_bytes`). -/
def workNeed (D : Descriptor) (i : Nat) : Nat :=
  ((Builder.info D D.fuel i).map (·.work)).getD 0

/-- The bytes a leaf of the level of node `i` needs: none for packed leaves, else a
size header, a child `Level` and the child's work area. -/
def leafWorkNeed (D : Descriptor) (i : Nat) : Nat :=
  workNeed D i - (8 + 32 * (depthFor ((D.node? i).getD default).chunks + 2))

/-- A `Work` buffer at `w` of at least `need` bytes. -/
def WorkFor (m : Memory) (w need : Nat) : Prop :=
  w % 8 = 0 ∧ need ≤ workSize m w ∧ Fits w (workSize m w)

/-- The walk fields of a `Level`, bytes 64 to 80. -/
def walkBytes (level : Nat) (p : Address) : Prop := Within (level + 64) 16 p

/-- The 64 input bytes of the `sha` ByteList. -/
def shaInput (m : Memory) (ctx : Nat) (p : Address) : Prop := Within (ctxSha m ctx + 24) 64 p

/-- The bytes the L0 merkleization helpers read besides their own buffers: the
descriptor, the `Ctx`, the `sha` ByteList and the zero roots. -/
def sharedReads (m : Memory) (ctx d : Nat) (p : Address) : Prop :=
  descriptorBytes m d p ∨ Within ctx 64 p ∨ Within (ctxSha m ctx) 88 p ∨ Within (ctxZero m ctx) (65 * 32) p

/-- A writable buffer `[w, w + n)` apart from the descriptor, the `Ctx`, the `sha`
ByteList's header and the value of the slot. -/
def ApartFromShared (m : Memory) (ctx d : Nat) (w n : Nat) : Prop :=
  Apart w n d (descriptorAt m d).size ∧ Apart w n ctx 64 ∧ Apart w n (ctxSha m ctx) 88 ∧
    Apart w n (ctxZero m ctx) (65 * 32)

/-- A writable buffer apart from every byte of a slot's value. -/
def ApartFromValue (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (w n : Nat) : Prop :=
  ∀ p : Address, slotSpan D m i s p → ¬Within w n p

/-- A range inside spine level `k` of a level of depth `SSZ_DEPTH_SPINE` (merkleization.md,
Type `Range`): `depth` is at most `2 k`, `lo` is `spineLo k` plus a multiple of `2 ^ depth`, and
the range ends within level `k`, which holds the `4 ^ k` leaves from `spineLo k = (4 ^ k - 1) / 3`
on. A spine level has `k` at most 32 (the leaf count is below 2^64). -/
def InSpineLevel (lo depth k : Nat) : Prop :=
  k ≤ 32 ∧ depth ≤ 2 * k ∧ spineLo k ≤ lo ∧ lo + 2 ^ depth ≤ spineLo (k + 1) ∧
    (lo - spineLo k) % 2 ^ depth = 0

/-- The start of a range of `ssz_subtree_root` (Type `Range`): aligned to its depth, or, for a level
of depth `SSZ_DEPTH_SPINE`, inside one spine level. The depth is at most that of the level, as
before. -/
def RangeStart (levelDepth lo depth : Nat) : Prop :=
  lo % 2 ^ depth = 0 ∨ (levelDepth = depthSpine ∧ ∃ k, InSpineLevel lo depth k)

/-- The range of `ssz_progressive_root` (Type `Range`): spine level `k` itself, `depth` = `2 k`
and `lo` = `(4 ^ k - 1) / 3`, for some `k` from 0 to 32. -/
def SpineStart (lo depth : Nat) : Prop := ∃ k, k ≤ 32 ∧ depth = 2 * k ∧ lo = spineLo k

/-! Stack bounds of the recursive helpers (merkleization.md, Limits).

One recursion step runs `ssz_level_root`, `ssz_progressive_root`, `ssz_subtree_root` and
`ssz_level_leaf` once each; the deepest step ends in `ssz_hash_pair` or
`ssz_child_level`. A type has at most 12 levels, so 12 steps bound the depth. -/

def cycleFrame : Isa → Nat
  | .x86_64 => 112 + 128 + 128 + 64
  | .arm64 => 144 + 144 + 128 + 96
  | .riscv64 => 144 + 144 + 128 + 96

def deepestCall : Isa → Nat
  | .x86_64 => max 104 576
  | .arm64 => max 128 512
  | .riscv64 => max 128 576

def recursiveStack (isa : Isa) : Nat := Builder.maxLevels * cycleFrame isa + deepestCall isa

end Ssz.Contract.L0
