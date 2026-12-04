import SszReference.Contract.L0

/-!
Contract of `ssz_value_level(ctx, node, slot, level)` (merkleization.md).

Role L0. Status `SSZ_OK` always. No state argument and no capacity argument.
A leaf: it calls nothing.
-/
namespace Ssz.Contract.ValueLevel

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

/-- Argument values in ABI order, then the ghost descriptor address. -/
structure Args where
  ctx : Nat
  node : Nat
  slot : Nat
  level : Nat
  /-- Ghost: the descriptor the L2 caller filled `ctx` from. Not a register. -/
  desc : Nat
  deriving Repr

def D (m : Memory) (a : Args) : Descriptor := descriptorAt m a.desc
def nodeIndex (m : Memory) (a : Args) : Nat := (D m a).nodeIndex a.node
def slotRef (m : Memory) (a : Args) : SlotRef := slotAt m a.slot

/-- Caller must.
- `ctx` is a `Ctx` filled from the valid descriptor at `desc`.
- `node` is the address of a `TypeNode` of that descriptor.
- `slot` holds a valid `Value` of that type, in one of the forms of Type `Slot`.
- `level` is a 96-byte `Level` buffer apart from every input (section 6). -/
def entry (m : Memory) (a : Args) : Prop :=
  Context m a.ctx a.desc ∧ (D m a).IsNodeAddr a.node ∧
  a.slot % 8 = 0 ∧ Fits a.slot 32 ∧
  SlotValid (D m a) m (nodeIndex m a) (slotRef m a) ∧
  a.level % 8 = 0 ∧ Fits a.level levelSize ∧
  ApartFromShared m a.ctx a.desc a.level levelSize ∧ Apart a.level levelSize a.slot 32 ∧
  ApartFromValue (D m a) m (nodeIndex m a) (slotRef m a) a.level levelSize

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  sharedReads m a.ctx a.desc p ∨ Within a.slot 32 p ∨
    slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p

/-- Write footprint: `level`. -/
def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.level levelSize p

/-- Reference result: status 0 and every field of `level` as `Reference.valueLevel` gives it. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsLevel m' a.level (valueLevel (D m a) m (nodeIndex m a) (slotRef m a))

def spec : Spec Args where
  name := "ssz_value_level"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  have h' : result m a s m' := h
  rw [h'.1]; decide

end Ssz.Contract.ValueLevel
