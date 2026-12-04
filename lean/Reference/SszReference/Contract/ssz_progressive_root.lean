import SszReference.Contract.L0

/-!
Contract of `ssz_progressive_root(ctx, level, range, work, out)` (merkleization.md).

Role L0. Status `SSZ_OK` always, so the rollback of the state argument `level`
holds trivially. `work` must have the bytes this level needs (entry condition). `level` is a
spine level (depth `SSZ_DEPTH_SPINE`) and `range` names spine level `k`.
-/
namespace Ssz.Contract.ProgressiveRoot

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

structure Args where
  ctx : Nat
  level : Nat
  range : Nat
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
def lo (m : Memory) (a : Args) : Nat := rangeLo m a.range
def depth (m : Memory) (a : Args) : Nat := rangeDepth m a.range

/-- Caller must.
- `ctx` is a `Ctx` filled from the valid descriptor at `desc`.
- `level` was written by `ssz_value_level` or `ssz_child_level` for a valid value.
- `level.depth` is `SSZ_DEPTH_SPINE`.
- `range` names spine level `k` (Type `Range`): `depth` is 2k for some k from 0 to 32, and `lo` is
  (4^k − 1) / 3.
- `work` has the bytes that this level needs (Type `Work`).
- `work` and `out` are apart from each other, from `level` and from every input.
- `ctx` is apart from the `sha` ByteList; the zero roots start at a multiple of 8,
  apart from the `sha` ByteList (serialization.md, Type `Ctx`).
- The type of `node` has at most 12 levels of nested types (the builder's `levels`;
  serialization.md, Type `TypeDescriptor`).
- The value and the descriptor are apart from the `sha` `ByteList`.
- `work` ends below address 2^64 (Type `Work`). -/
def entry (m : Memory) (a : Args) : Prop :=
  Context m a.ctx a.desc ∧ LevelOf (D m a) m a.node a.slot (L m a) ∧
  a.level % 8 = 0 ∧ Fits a.level levelSize ∧ a.range % 8 = 0 ∧ Fits a.range 16 ∧
  (L m a).depth = depthSpine ∧ SpineStart (lo m a) (depth m a) ∧
  WorkFor m a.work (workNeed (D m a) a.node) ∧ RootBuffer a.out ∧
  Apart a.work (workSize m a.work) a.out 32 ∧
  Apart a.work (workSize m a.work) a.level levelSize ∧ Apart a.out 32 a.level levelSize ∧
  Apart a.work (workSize m a.work) a.range 16 ∧ Apart a.out 32 a.range 16 ∧
  ApartFromShared m a.ctx a.desc a.work (workSize m a.work) ∧ ApartFromShared m a.ctx a.desc a.out 32 ∧
  ApartFromShared m a.ctx a.desc a.level levelSize ∧
  ApartFromValue (D m a) m a.node a.slot a.work (workSize m a.work) ∧
  ApartFromValue (D m a) m a.node a.slot a.out 32 ∧
  ApartFromValue (D m a) m a.node a.slot a.level levelSize ∧
  Apart a.ctx 64 (ctxSha m a.ctx) 88 ∧
  ctxZero m a.ctx % 8 = 0 ∧ Apart (ctxZero m a.ctx) (65 * 32) (ctxSha m a.ctx) 88 ∧
  ((Builder.info (D m a) (D m a).fuel a.node).map (·.levels)).getD 0 ≤ Builder.maxLevels ∧
  Apart a.desc (D m a).size (ctxSha m a.ctx) 88 ∧
  ApartFromValue (D m a) m a.node a.slot (ctxSha m a.ctx) 88 ∧
  a.work + workSize m a.work < 2 ^ 64

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  sharedReads m a.ctx a.desc p ∨ Within a.level levelSize p ∨ Within a.range 16 p ∨
    slotSpan (D m a) m a.node a.slot p

/-- Write footprint: `out`, `work`, the walk fields of `level` and the `sha` input bytes. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p ∨ Within a.work (workSize m a.work) p ∨ walkBytes a.level p ∨ shaInput m a.ctx p

def state (_ : Memory) (a : Args) (p : Address) : Prop := Within a.level levelSize p

/-- Reference result: status 0, `out` as the spine from level `k` on gives it (`Reference.spineWith`
over the leaves of `level`),
`level` still a valid level of the same value (its walk fields may move), and the size
field of `work` unchanged (`ssz_build_proof` calls it many times with one work area). -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
    rootAt m' a.out = spineWith (leafRoot (D m a) m (valueFuel (D m a)) (L m a)) (L m a).count
        (lo m a) (depth m a) ∧
    WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt m' a.level) ∧
    workSize m' a.work = workSize m a.work

def spec : Spec Args where
  name := "ssz_progressive_root"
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

end Ssz.Contract.ProgressiveRoot
