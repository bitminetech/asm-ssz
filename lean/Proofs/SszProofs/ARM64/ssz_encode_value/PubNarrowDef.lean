import SszProofs.ARM64.ssz_encode_value.Bound

/-!
The narrow public trace statement of `ssz_encode_value` on ARM64.

`RdN m a`: the bytes that fix the trace: the descriptor, the three `Ctx` words the code
reads (`nodes`, `fields`, `write`: bytes ctx to ctx + 24), the three `Slot` words (`p`, `b`,
`form`: bytes slot to slot + 24), `cursor.out` (8 bytes) and the value's span. A caller writes
only these words of the slot and the cursor. They lie inside the contract's `readable`; the
SHA message area of `ctx.sha`, the `ctx.zero` tables, the slot's `scope` word and the second
cursor word are not in `RdN`.

`PublicTraceN`: two runs from entries that agree on `RdN` and have the same placement and
stack pointer (`machine.samePublic`) have the same reads, writes, calls and step count.
Compare `spec.PublicTrace`, whose agreement is on all of `readable`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue

def RdN (m : Bytes) (a : Args) (p : Address) : Prop :=
  (Ssz.Layout.descriptorBytes m a.desc p ∨ Ssz.Layout.Within a.ctx 24 p) ∨ Ssz.Layout.Within a.slot 24 p ∨
    Ssz.Layout.Within a.cursor 8 p ∨ Ssz.Contract.L0.slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p

def PublicTraceN : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂, spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, RdN m₁ a p → m₁ p = m₂ p) → machine.exec e₁ f₁ r₁ → machine.exec e₂ f₂ r₂ →
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧ r₁.steps = r₂.steps

end Ssz.ARM64.ssz_encode_value
