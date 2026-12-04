import SszReference.Contract.L0

/-!
Contract of `ssz_level_leaf(ctx, level, index, work, out)` (merkleization.md).

Role L0. Status `SSZ_OK` always, so the rollback of the state argument `level`
holds trivially. `work` is scratch whose size the caller gives. When the leaves
are child values (the level is not packed) the entry condition requires the
bytes a leaf needs, as merkleization.md requires, so no `BUFFER_TOO_SMALL` path
exists. A packed leaf never reads or writes `work`, so for a packed level the
entry asks nothing of `work` and the footprint leaves it out.
-/
namespace Ssz.Contract.LevelLeaf

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

structure Args where
  ctx : Nat
  level : Nat
  index : Nat
  work : Nat
  out : Nat
  /-- Ghost: the descriptor the L2 caller filled `ctx` from. -/
  desc : Nat
  /-- Ghost: the node number and slot whose value `level` describes. -/
  node : Nat
  slot : SlotRef
  deriving Repr

def D (m : Memory) (a : Args) : Descriptor := descriptorAt m a.desc
def L (m : Memory) (a : Args) : Level := levelAt m a.level
def idx (m : Memory) (a : Args) : Nat := u64At m a.index

/-- Caller must.
- `ctx` is a `Ctx` filled from the valid descriptor at `desc`.
- `level` was written by `ssz_value_level` or `ssz_child_level` for a valid value.
- `index` is below `level.count`.
- When the leaves are child values (the level is not packed), `work` has the bytes
  that a leaf of this level needs (Type `Work`) and is apart from `out`, `level`,
  `index` and every input.
- `out` is apart from `level`, `index` and every input.
- `ctx` is apart from the `sha` ByteList; the zero roots start at a multiple of 8,
  apart from the `sha` ByteList (serialization.md, Type `Ctx`).
- The type of `node` has at most 12 levels of nested types (the builder's `levels`;
  serialization.md, Type `TypeDescriptor`).
- The value and the descriptor are apart from the `sha` `ByteList`.
- When the level is not packed, `work` ends below address 2^64 (Type `Work`). -/
def entry (m : Memory) (a : Args) : Prop :=
  Context m a.ctx a.desc ∧ LevelOf (D m a) m a.node a.slot (L m a) ∧
  a.level % 8 = 0 ∧ Fits a.level levelSize ∧ a.index % 8 = 0 ∧ Fits a.index 8 ∧
  idx m a < (L m a).count ∧
  ((L m a).mode ≠ modePacked →
    WorkFor m a.work (max 8 (leafWorkNeed (D m a) a.node)) ∧
    Apart a.work (workSize m a.work) a.out 32 ∧
    Apart a.work (workSize m a.work) a.level levelSize ∧
    Apart a.work (workSize m a.work) a.index 8 ∧
    ApartFromShared m a.ctx a.desc a.work (workSize m a.work) ∧
    ApartFromValue (D m a) m a.node a.slot a.work (workSize m a.work)) ∧
  RootBuffer a.out ∧
  Apart a.out 32 a.level levelSize ∧ Apart a.out 32 a.index 8 ∧
  ApartFromShared m a.ctx a.desc a.out 32 ∧
  ApartFromShared m a.ctx a.desc a.level levelSize ∧
  ApartFromValue (D m a) m a.node a.slot a.out 32 ∧
  ApartFromValue (D m a) m a.node a.slot a.level levelSize ∧
  Apart a.ctx 64 (ctxSha m a.ctx) 88 ∧
  ctxZero m a.ctx % 8 = 0 ∧ Apart (ctxZero m a.ctx) (65 * 32) (ctxSha m a.ctx) 88 ∧
  ((Builder.info (D m a) (D m a).fuel a.node).map (·.levels)).getD 0 ≤ Builder.maxLevels ∧
  Apart a.desc (D m a).size (ctxSha m a.ctx) 88 ∧
  ApartFromValue (D m a) m a.node a.slot (ctxSha m a.ctx) 88 ∧
  ((L m a).mode ≠ modePacked → a.work + workSize m a.work < 2 ^ 64)

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  sharedReads m a.ctx a.desc p ∨ Within a.level levelSize p ∨ Within a.index 8 p ∨
    slotSpan (D m a) m a.node a.slot p

/-- Write footprint: `out`, `work` when the level is not packed, the walk fields of
`level` and the `sha` input bytes. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p ∨ ((L m a).mode ≠ modePacked ∧ Within a.work (workSize m a.work) p) ∨
    walkBytes a.level p ∨ shaInput m a.ctx p

def state (_ : Memory) (a : Args) (p : Address) : Prop := Within a.level levelSize p

/-- Reference result: status 0, `out` as `Reference.leafRoot` gives it (32 zero bytes at a gap of a
progressive container), the walk fields of `level` as `Reference.childLevel` moves them for a
leaf that is a value (not at all at a gap), and,
when the level is not packed, the size field of `work` unchanged (`ssz_subtree_root`
calls every leaf with one work area). -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  let L₀ := L m a
  let walk := if L₀.mode = modePacked then (L₀.walkI, L₀.walkV) else (childLevel (D m a) m L₀ (idx m a)).2
  status = Status.OK ∧
    rootAt m' a.out = leafRoot (D m a) m (valueFuel (D m a)) L₀ (idx m a) ∧
    HoldsU64 m' (a.level + 64) walk.1 ∧ HoldsU64 m' (a.level + 72) walk.2 ∧
    (L₀.mode ≠ modePacked → workSize m' a.work = workSize m a.work)

def spec : Spec Args where
  name := "ssz_level_leaf"
  entry := entry
  readable := readable
  writable := writable
  state := state
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["ssz_subtree_root", "ssz_hash_pair", "ssz_level_leaf", "ssz_child_level", "ssz_level_root",
    "ssz_progressive_root", "ssz_active_fields_word", "ssz_value_level", "crypto_sha256"]
  stackBound isa _ _ := recursiveStack isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  have h' : result m a s m' := h
  rw [h'.1]; decide

end Ssz.Contract.LevelLeaf
