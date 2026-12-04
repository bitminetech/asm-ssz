import SszReference.Contract.L0

/-!
Contract of `ssz_child_level(ctx, level, index, child)` (merkleization.md).

Role L0. Status `SSZ_OK`, except `SSZ_PATH_INTO_GAP` in `SSZ_MODE_POSITIONS` at a position that
holds no field: then `child` is not written and the walk fields of `level` are not touched, so the
rollback of the state argument `level` holds. No capacity argument.
-/
namespace Ssz.Contract.ChildLevel

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

/-- Argument values in ABI order (`index` is the address of a u64), then ghosts. -/
structure Args where
  ctx : Nat
  level : Nat
  index : Nat
  child : Nat
  /-- Ghost: the descriptor the L2 caller filled `ctx` from. -/
  desc : Nat
  /-- Ghost: the node and slot whose value `level` describes. -/
  node : Nat
  slot : SlotRef
  deriving Repr

def D (m : Memory) (a : Args) : Descriptor := descriptorAt m a.desc
def L (m : Memory) (a : Args) : Level := levelAt m a.level
def idx (m : Memory) (a : Args) : Nat := u64At m a.index

/-- Caller must.
- `ctx` is a `Ctx` filled from the valid descriptor at `desc`.
- `level` was written by `ssz_value_level` or `ssz_child_level` for a valid value.
- The mode of `level` is not `SSZ_MODE_PACKED`, and `index` is below `level.count`.
- `child` is a 96-byte `Level` buffer apart from `level` and every input. -/
def entry (m : Memory) (a : Args) : Prop :=
  Context m a.ctx a.desc ∧ LevelOf (D m a) m a.node a.slot (L m a) ∧
  a.level % 8 = 0 ∧ Fits a.level levelSize ∧ a.index % 8 = 0 ∧ Fits a.index 8 ∧
  (L m a).mode ≠ modePacked ∧ idx m a < (L m a).count ∧
  a.child % 8 = 0 ∧ Fits a.child levelSize ∧
  Apart a.child levelSize a.level levelSize ∧ Apart a.child levelSize a.index 8 ∧
  ApartFromShared m a.ctx a.desc a.child levelSize ∧
  ApartFromShared m a.ctx a.desc a.level levelSize ∧
  ApartFromValue (D m a) m a.node a.slot a.child levelSize ∧
  ApartFromValue (D m a) m a.node a.slot a.level levelSize

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  sharedReads m a.ctx a.desc p ∨ Within a.level levelSize p ∨ Within a.index 8 p ∨
    slotSpan (D m a) m a.node a.slot p

/-- Write footprint: `child` and the walk fields of `level`. -/
def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.child levelSize p ∨ walkBytes a.level p

/-- The state bytes: `level`. -/
def state (_ : Memory) (a : Args) (p : Address) : Prop := Within a.level levelSize p

/-- Reference result. At a gap (`Reference.childGap`): `SSZ_PATH_INTO_GAP`, `child` not written and
the walk fields of `level` as they were. Else status 0, `child` as `Reference.childLevel` gives it,
and the walk fields of `level` as it moves them. (Two implications, not an `if`: a statement that
branches on `childGap` would make `whnf` evaluate the condition.) -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  let r := childLevel (D m a) m (L m a) (idx m a)
  (childGap (D m a) (L m a) (idx m a) = true →
    status = Status.PATH_INTO_GAP ∧ (∀ p, Within a.child levelSize p → m' p = m p) ∧
      HoldsU64 m' (a.level + 64) r.2.1 ∧ HoldsU64 m' (a.level + 72) r.2.2) ∧
  (childGap (D m a) (L m a) (idx m a) = false →
    status = Status.OK ∧ HoldsLevel m' a.child r.1 ∧
      HoldsU64 m' (a.level + 64) r.2.1 ∧ HoldsU64 m' (a.level + 72) r.2.2)

def spec : Spec Args where
  name := "ssz_child_level"
  entry := entry
  readable := readable
  writable := writable
  state := state
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["ssz_value_level"]
  stackBound
    | .x86_64, _, _ => 104
    | .arm64, _, _ => 128
    | .riscv64, _, _ => 128

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  have h' : result m a s m' := h
  have hs : s = Status.PATH_INTO_GAP ∨ s = Status.OK := by
    cases hg : childGap (D m a) (L m a) (idx m a) with
    | true => exact Or.inl (h'.1 hg).1
    | false => exact Or.inr (h'.2 hg).1
  rcases hs with h1 | h1 <;> (rw [h1]; decide)

end Ssz.Contract.ChildLevel
