import SszProofs.X86_64.ssz_decode_value.DecodePubLeafBool
import SszProofs.X86_64.ssz_decode_value.DecodePubLeafScalar

/-! Pair the fixed-size leaf paths, with the bit-vector padding check factored out. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec

/-- The bit-vector leaf after its common input-bound checks. -/
def BitVectorCase : Prop :=
  ∀ {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    LeafBoundsState e₁ m₁ a u₁ → LeafBoundsState e₂ m₂ a u₂ →
    (slotRef m₁ a).form = formPlace → (nd m₁ a).sszSize ≠ 0 → (nd m₁ a).kind = kindBitVector →
    scope m₁ a = (nd m₁ a).sszSize → ¬endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem fixed_leaf_same (bv : BitVectorCase) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (P₁ : PlacedState e₁ m₁ a u₁) (P₂ : PlacedState e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0)
    (cont : (nd m₁ a).kind ≠ kindContainer) (vec : (nd m₁ a).kind ≠ kindVector)
    (w₁ : ctxWrite m₁ a.ctx = 0) (w₂ : ctxWrite m₂ a.ctx = 0) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have m₁' : writes m₁ a = false := by simp [writes, w₁]
  have m₂' : writes m₂ a = false := by simp [writes, w₂]
  by_cases sc : scope m₁ a = (nd m₁ a).sszSize
  · obtain ⟨t₁, v₁, t₂, v₂, p₁, p₂, L₁, L₂, S⟩ := leaf_bounds_same h₁ h₂ E A P₁ P₂ fixed cont vec sc
    have rest : PairedRest e₁ e₂ m₁ m₂ a v₁ v₂ := by
      by_cases short : endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize
      · exact leaf_short_refusal h₁ h₂ E A L₁ L₂ place fixed cont vec sc short m₁' m₂'
      · by_cases bool : (nd m₁ a).kind = kindBoolean
        · exact leaf_boolean_agree h₁ h₂ E A L₁ L₂ place fixed bool sc short w₁ w₂
        · by_cases bits : (nd m₁ a).kind = kindBitVector
          · exact bv h₁ h₂ E A L₁ L₂ place fixed bits sc short w₁ w₂
          · exact leaf_scalar_agree h₁ h₂ E A L₁ L₂ short bool bits w₁ w₂
    obtain ⟨k, x₁, s₁, x₂, s₂, q₁, q₂, last, T⟩ := rest
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, last, SameObs.run_app p₁.run p₂.run S T⟩
  · exact leaf_scope_refusal h₁ h₂ E A P₁ P₂ place fixed cont vec sc m₁' m₂'

end Ssz.X86_64.ssz_decode_value.DecodePub
