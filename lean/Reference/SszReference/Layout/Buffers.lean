import SszReference.Layout.Memory
import Reference.SHA256
import EthLib.Serialization.Ssz.Merkle.Tree

/-!
Byte layouts of the asm-ssz buffers that are not SSZ values: `ByteList`,
`Root`, `GeneralizedIndex`, `Branch`, `Path`, `PartRef`, `Scratch`, `Ctx`,
`Slot`, `Cursor`, `Level`, `Range` and `Work`.

Offsets come from include/ssz.inc. Rules come from docs/reference/*.md and
ARCHITECTURE.md section 6. A layout predicate grants no memory permission:
accessible extents are separate conditions of each contract.
-/
namespace Ssz.Layout

open Crypto.Baseline

/-! ## ByteList (serialization.md, Type `ByteList`) -/

/-- The `ByteList` at `a`, in asm-crypto's portable form. -/
def byteListAt (m : Memory) (a : Nat) : Crypto.Reference.ByteList :=
  ⟨u64At m a, u64At m (a + 8), bytesAt m (a + u64At m (a + 8)) (u64At m (a + 16))⟩

/-- The header fields of the `ByteList` at `a`. -/
def byteListSize (m : Memory) (a : Nat) : Nat := u64At m a
def byteListOffset (m : Memory) (a : Nat) : Nat := u64At m (a + 8)
def byteListCount (m : Memory) (a : Nat) : Nat := u64At m (a + 16)

/-- A valid `ByteList` header at `a`: 8-aligned start, `offset` at least 24 and a
multiple of 8, `offset + count` at most `size`, and the buffer below 2^64.
The bytes after the header may be anything. -/
def ByteListHeader (m : Memory) (a : Nat) : Prop :=
  a % 8 = 0 ∧ 24 ≤ byteListOffset m a ∧ byteListOffset m a % 8 = 0 ∧
  byteListOffset m a + byteListCount m a ≤ byteListSize m a ∧ Fits a (byteListSize m a)

/-- The used bytes of the `ByteList` at `a`. -/
def byteListBytes (m : Memory) (a : Nat) : ByteArray :=
  bytesAt m (a + byteListOffset m a) (byteListCount m a)

theorem byteListHeader_wellFormed (m : Memory) (a : Nat) (h : ByteListHeader m a) :
    (byteListAt m a).WellFormed := by
  obtain ⟨_, low, aligned, fits, _⟩ := h
  simp only [byteListOffset, byteListCount, byteListSize] at low aligned fits
  simp only [Crypto.Reference.ByteList.WellFormed, byteListAt, bytesAt_size]
  omega

/-! ## Root (merkleization.md, Type `Root`) -/

/-- The 32 bytes of a `Root` at `a`. -/
def rootAt (m : Memory) (a : Nat) : ByteArray := bytesAt m a 32

/-- A `Root` buffer: 8-aligned and below 2^64. -/
def RootBuffer (a : Nat) : Prop := a % 8 = 0 ∧ Fits a 32

/-! ## GeneralizedIndex (proofs.md, Type `GeneralizedIndex`) -/

def gindexAt (m : Memory) (a : Nat) : Nat := u64At m a

def GindexBuffer (a : Nat) : Prop := a % 8 = 0 ∧ Fits a 8

/-! ## Branch (proofs.md, Type `Branch`) -/

def branchSize (m : Memory) (a : Nat) : Nat := u64At m a
def branchOffset (m : Memory) (a : Nat) : Nat := u64At m (a + 8)
def branchCount (m : Memory) (a : Nat) : Nat := u64At m (a + 16)

/-- A valid `Branch` header: as a `ByteList`, with 32-byte entries. -/
def BranchHeader (m : Memory) (a : Nat) : Prop :=
  a % 8 = 0 ∧ 24 ≤ branchOffset m a ∧ branchOffset m a % 8 = 0 ∧
  branchOffset m a + 32 * branchCount m a ≤ branchSize m a ∧ Fits a (branchSize m a)

/-- The nodes of the `Branch` at `a`, from the leaf up. -/
def branchNodes (m : Memory) (a : Nat) : List ByteArray :=
  (List.range (branchCount m a)).map fun k => bytesAt m (a + branchOffset m a + 32 * k) 32

/-- A `Branch` output buffer whose caller set only `size`: 8-aligned and below 2^64. -/
def BranchOutput (m : Memory) (a : Nat) : Prop :=
  a % 8 = 0 ∧ 24 ≤ branchSize m a ∧ Fits a (branchSize m a)

/-! ## Path (proofs.md, Type `Path`) -/

def pathSize (m : Memory) (a : Nat) : Nat := u64At m a
def pathOffset (m : Memory) (a : Nat) : Nat := u64At m (a + 8)
def pathCount (m : Memory) (a : Nat) : Nat := u64At m (a + 16)

/-- A valid `Path` header; the steps may be anything. -/
def PathHeader (m : Memory) (a : Nat) : Prop :=
  a % 8 = 0 ∧ 24 ≤ pathOffset m a ∧ pathOffset m a % 8 = 0 ∧
  pathOffset m a + 8 * pathCount m a ≤ pathSize m a ∧ Fits a (pathSize m a)

/-- The u64 steps of the `Path` at `a`. -/
def pathSteps (m : Memory) (a : Nat) : List Nat :=
  (List.range (pathCount m a)).map fun k => u64At m (a + pathOffset m a + 8 * k)

/-- `SSZ_STEP_LENGTH`. -/
def stepLength : Nat := 2 ^ 64 - 1

/-! ## PartRef (serialization.md, Type `PartRef`) -/

def partOffset (m : Memory) (a : Nat) : Nat := u64At m a
def partCount (m : Memory) (a : Nat) : Nat := u64At m (a + 8)

/-! ## Scratch (serialization.md, Type `Scratch`) -/

/-- Offsets inside `Scratch` (include/ssz.inc). -/
def scrSha : Nat := 8
def scrCtx : Nat := 96
def scrLevel : Nat := 160
def scrWork : Nat := 256

def scratchSize (m : Memory) (a : Nat) : Nat := u64At m a

/-- A `Scratch` buffer whose caller set only `size`: 8-aligned, at least the size
field, and below 2^64. Sufficient capacity is a separate condition. -/
def ScratchBuffer (m : Memory) (a : Nat) : Prop :=
  a % 8 = 0 ∧ 8 ≤ scratchSize m a ∧ Fits a (scratchSize m a)

/-! ## The `sha` ByteList and the zero roots -/

/-- The 88-byte `sha` ByteList that each L2 function writes at scratch + 8:
size 88, offset 24, count 64. -/
def ShaList (m : Memory) (a : Nat) : Prop :=
  a % 8 = 0 ∧ Fits a 88 ∧ u64At m a = 88 ∧ u64At m (a + 8) = 24 ∧ u64At m (a + 16) = 64

/-- The table of include/ssz_zero_hashes.inc: the root of the all-zero tree of each
depth from 0 to 64, 32 bytes each. -/
def ZeroTable (m : Memory) (a : Nat) : Prop :=
  Fits a (65 * 32) ∧
    ∀ d, d ≤ 64 → bytesAt m (a + 32 * d) 32 = EthLib.Serialization.Ssz.zeroSubtree d

/-! ## Ctx (serialization.md, Type `Ctx`) -/

def ctxNodes (m : Memory) (c : Nat) : Nat := u64At m c
def ctxFields (m : Memory) (c : Nat) : Nat := u64At m (c + 8)
def ctxWrite (m : Memory) (c : Nat) : Nat := u64At m (c + 16)
def ctxEnd (m : Memory) (c : Nat) : Nat := u64At m (c + 24)
def ctxSha (m : Memory) (c : Nat) : Nat := u64At m (c + 32)
def ctxZero (m : Memory) (c : Nat) : Nat := u64At m (c + 40)

/-! ## Slot (serialization.md, Type `Slot`) -/

def slotP (m : Memory) (s : Nat) : Nat := u64At m s
def slotB (m : Memory) (s : Nat) : Nat := u64At m (s + 8)
def slotForm (m : Memory) (s : Nat) : Nat := u64At m (s + 16)
def slotScope (m : Memory) (s : Nat) : Nat := u64At m (s + 24)

def formPlace : Nat := 0
def formNested : Nat := 1
def formTop : Nat := 2

/-! ## Cursor (serialization.md, Type `Cursor`) -/

def cursorOut (m : Memory) (c : Nat) : Nat := u64At m c
def cursorPos (m : Memory) (c : Nat) : Nat := u64At m c
def cursorNext (m : Memory) (c : Nat) : Nat := u64At m (c + 8)

/-! ## Level (merkleization.md, Type `Level`) -/

/-- The ten fields of a `Level`, in order. -/
structure Level where
  mode : Nat
  count : Nat
  a : Nat
  b : Nat
  c : Nat
  depth : Nat
  mixin : Nat
  length : Nat
  walkI : Nat
  walkV : Nat
  deriving DecidableEq, Repr

def modePacked : Nat := 0
def modeFixed : Nat := 1
def modeVariable : Nat := 2
def modeFields : Nat := 3
/-- `SSZ_MODE_POSITIONS`: the leaves are the layout positions of a progressive container. -/
def modePositions : Nat := 4

/-- `SSZ_MIXIN_NONE`, `SSZ_MIXIN_LENGTH`, `SSZ_MIXIN_ACTIVE_FIELDS`. -/
def mixinNone : Nat := 0
def mixinLength : Nat := 1
def mixinActiveFields : Nat := 2

/-- `SSZ_DEPTH_SPINE`: the `Level.depth` of a progressive spine (`depthFor SSZ_CHUNKS_SPINE`). -/
def depthSpine : Nat := 64

/-- `SSZ_CHUNKS_SPINE`: the `TypeNode.chunks` of a progressive type, 2^64 − 1. -/
def chunksSpine : Nat := 2 ^ 64 - 1

/-- `SSZ_FIELD_POSITION_SHIFT`: the layout position of a progressive container field sits
in bits 8 and up of `TypeField.flags`. -/
def fieldPositionShift : Nat := 8

def levelSize : Nat := 96

/-- A `Level` of all zero fields. `ssz_child_level` writes no child at a gap; the reference
`childLevel` gives this level there, and no caller reads it. -/
def emptyLevel : Level := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def levelAt (m : Memory) (a : Nat) : Level :=
  ⟨u64At m a, u64At m (a + 8), u64At m (a + 16), u64At m (a + 24), u64At m (a + 32),
    u64At m (a + 40), u64At m (a + 48), u64At m (a + 56), u64At m (a + 64), u64At m (a + 72)⟩

/-- The `Level` at `a` holds `l`, every field below 2^64. -/
def HoldsLevel (m : Memory) (a : Nat) (l : Level) : Prop :=
  HoldsU64 m a l.mode ∧ HoldsU64 m (a + 8) l.count ∧ HoldsU64 m (a + 16) l.a ∧
  HoldsU64 m (a + 24) l.b ∧ HoldsU64 m (a + 32) l.c ∧ HoldsU64 m (a + 40) l.depth ∧
  HoldsU64 m (a + 48) l.mixin ∧ HoldsU64 m (a + 56) l.length ∧ HoldsU64 m (a + 64) l.walkI ∧
  HoldsU64 m (a + 72) l.walkV

/-! ## Range (merkleization.md, Type `Range`) -/

def rangeLo (m : Memory) (a : Nat) : Nat := u64At m a
def rangeDepth (m : Memory) (a : Nat) : Nat := u64At m (a + 8)

/-! ## Work (merkleization.md, Type `Work`) -/

def workSize (m : Memory) (a : Nat) : Nat := u64At m a

end Ssz.Layout
