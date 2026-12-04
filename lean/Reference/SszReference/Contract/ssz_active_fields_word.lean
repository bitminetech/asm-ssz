import SszReference.Contract.L0
import SszReference.Progressive.ActiveFields

/-!
Contract of `ssz_active_fields_word(ctx, node, out)` (merkleization.md).

Role L0, a leaf. Status `SSZ_OK` always. No state argument and no capacity argument.
It reads `ctx.fields`, the `TypeNode` and the field records of the container, and writes
the 32 bytes of `out`.
-/
namespace Ssz.Contract.ActiveFieldsWord

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

/-- Argument values in ABI order, then the ghost descriptor address. -/
structure Args where
  ctx : Nat
  node : Nat
  out : Nat
  /-- Ghost: the descriptor the L2 caller filled `ctx` from. Not a register. -/
  desc : Nat
  deriving Repr

def D (m : Memory) (a : Args) : Descriptor := descriptorAt m a.desc

/-- The layout positions of the fields of the container at `node`, in field order. -/
def positions (m : Memory) (a : Args) : List Nat := (D m a).positionsOf (nodeAt m a.node)

/-- Caller must.
- `ctx` is a `Ctx` filled from the valid descriptor at `desc`.
- `node` is the address of a `TypeNode` of that descriptor, a progressive container: kind
  `SSZ_KIND_CONTAINER` and `chunks` `SSZ_CHUNKS_SPINE`.
- `out` is a `Root` buffer apart from `ctx` and the descriptor. -/
def entry (m : Memory) (a : Args) : Prop :=
  Context m a.ctx a.desc ∧ (D m a).IsNodeAddr a.node ∧
  (nodeAt m a.node).kind = kindContainer ∧ (nodeAt m a.node).chunks = chunksSpine ∧
  RootBuffer a.out ∧ Apart a.out 32 a.ctx 64 ∧ Apart a.out 32 a.desc (D m a).size

/-- Reads: `ctx.fields`, the `TypeNode` and the field records. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.ctx + 8) 8 p ∨ descriptorBytes m a.desc p

/-- Write footprint: `out`. -/
def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.out 32 p

/-- Reference result: status 0 and `out` holds the active fields word of the layout positions
of the fields (`Reference.activeWordOf`). -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ rootAt m' a.out = activeWordOf (positions m a)

def spec : Spec Args where
  name := "ssz_active_fields_word"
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

end Ssz.Contract.ActiveFieldsWord
