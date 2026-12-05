import SszReference.Layout.Descriptor
import SszReference.Layout.Buffers

/-!
A `Ctx` that an L2 function filled from a valid `TypeDescriptor`
(serialization.md, Type `Ctx`), and the shared memory conditions of the L0
helpers' `Slot` argument.
-/
namespace Ssz.Layout

open Crypto.Baseline

/-- `ctx` is a `Ctx` that an L2 function filled from the descriptor at `d`:
`nodes` and `fields` address its records, `sha` names a `sha` ByteList with its
header set, `zero` names the 65 zero roots, and `write` is 0 or 1. The fields
`end` and `write` are given meaning by the deserialize and serialize helpers. -/
def CtxFor (m : Memory) (c d : Nat) : Prop :=
  let D := descriptorAt m d
  c % 8 = 0 ∧ Fits c 64 ∧
  ctxNodes m c = d + D.nodesOffset ∧ ctxFields m c = d + D.fieldsOffset ∧
  ShaList m (ctxSha m c) ∧ ZeroTable m (ctxZero m c) ∧ (ctxWrite m c = 0 ∨ ctxWrite m c = 1)

/-- The node number of a `TypeNode` address. -/
def Descriptor.nodeIndex (D : Descriptor) (addr : Nat) : Nat :=
  (addr - (D.base + D.nodesOffset)) / nodeStride

/-- A `TypeNode` address of the descriptor. -/
def Descriptor.IsNodeAddr (D : Descriptor) (addr : Nat) : Prop :=
  ∃ i, i < D.nodesCount ∧ addr = D.nodeAddr i

/-- The three fields of a `Slot` that name a value. -/
structure SlotRef where
  p : Nat
  b : Nat
  form : Nat
  deriving DecidableEq, Repr

def slotAt (m : Memory) (s : Nat) : SlotRef := ⟨slotP m s, slotB m s, slotForm m s⟩

end Ssz.Layout
