import SszProofs.X86_64.ssz_decode_value.DecodePubPartOther
import SszProofs.X86_64.ssz_decode_value.DecodePubPartContainer

/-! Composition of the part paths at label 30. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

/-- The non-container part bodies, entered after the public kind tests. -/
def OtherPartsAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 →
    s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    (nd m₁ a).kind ≠ kindContainer →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    PartLabel e₁ m₁ a u₁ r b s₁ (otherPartTarget m₁ a) →
    PartLabel e₂ m₂ a u₂ r b s₂ (otherPartTarget m₁ a) →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem part_same_of_other {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (other : OtherPartsAt m₁ a) (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (sPos : s₂.pos = s₁.pos) (sNext : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (L₁ : PartState e₁ m₁ a u₁ r b s₁) (L₂ : PartState e₂ m₂ a u₂ r b s₂) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, t₂, v₂, p₁, p₂, C₁, C₂, S⟩ := part_head_same h₁ h₂ E L₁ L₂
  by_cases c : (nd m₁ a).kind = kindContainer
  · obtain ⟨n, x₁, w₁, x₂, w₂, q₁, q₂, endState, T⟩ :=
      part_container_same h₁ h₂ E A ih₁ ih₂ traceIH mode₁ mode₂ C₁ C₂ c
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, endState, SameObs.run_app p₁.run p₂.run S T⟩
  · obtain ⟨n, x₁, w₁, x₂, w₂, q₁, q₂, D₁, D₂, T⟩ := other_part_head_same h₁ h₂ E A C₁ C₂ c
    obtain ⟨k, y₁, z₁, y₂, z₂, g₁, g₂, endState, U⟩ :=
      other h₁ h₂ E A mode₁ mode₂ sPos sNext c L₁.atPart L₂.atPart D₁ D₂
    exact ⟨_, _, _, _, _, (p₁.append q₁).append g₁, (p₂.append q₂).append g₂, endState,
      SameObs.run_app (p₁.append q₁).run (p₂.append q₂).run (SameObs.run_app p₁.run p₂.run S T) U⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
