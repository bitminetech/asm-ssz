import SszProofs.X86_64.ssz_decode_value.DecodePubLeafBits

/-! The bounded measurement trace reduces to the decoder's part, vector and container paths. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (DecodeMeasureTrace)

structure RecursiveCasesAt (m₁ : Bytes) (a : Args) : Prop where
  placed : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → (slotRef m₁ a).form = formPlace →
    ((nd m₁ a).sszSize = 0 ∨ (nd m₁ a).kind = kindContainer ∨ (nd m₁ a).kind = kindVector) →
    PlacedState e₁ m₁ a u₁ → PlacedState e₂ m₂ a u₂ → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂
  nonplace : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {b₁ b₂ u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → (slotRef m₁ a).form ≠ formPlace →
    NonplaceState e₁ m₁ a b₁ u₁ → NonplaceState e₂ m₂ a b₂ u₂ → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

abbrev RecursiveCases : Prop := ∀ {m₁ a}, RecursiveCasesAt m₁ a

theorem measure_trace_at_of_recursive_cases {m₁ : Bytes} {a : Args} (C : RecursiveCasesAt m₁ a) :
    TraceAt m₁ a := by
  apply measure_trace_at_of_cases
  refine ⟨?_, C.nonplace⟩
  intro e₁ e₂ m₂ u₁ u₂ h₁ h₂ E A w₁ w₂ place S₁ S₂
  by_cases z : (nd m₁ a).sszSize = 0
  · exact C.placed h₁ h₂ E A w₁ w₂ place (Or.inl z) S₁ S₂
  by_cases c : (nd m₁ a).kind = kindContainer
  · exact C.placed h₁ h₂ E A w₁ w₂ place (Or.inr (Or.inl c)) S₁ S₂
  by_cases v : (nd m₁ a).kind = kindVector
  · exact C.placed h₁ h₂ E A w₁ w₂ place (Or.inr (Or.inr v)) S₁ S₂
  exact fixed_leaf_same bitvector_case h₁ h₂ E A S₁ S₂ place z c v w₁ w₂

theorem measure_trace_of_recursive_cases (C : RecursiveCases) : DecodeMeasureTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂
  exact measure_trace_at_of_recursive_cases (C (m₁ := m₁) (a := a)) e₁ e₂ m₂ f₁ f₂ r₁ r₂

end Ssz.X86_64.ssz_decode_value.DecodePub
