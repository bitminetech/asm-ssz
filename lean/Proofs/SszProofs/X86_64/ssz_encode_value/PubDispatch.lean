import SszProofs.X86_64.ssz_encode_value.PubTwoDef
import SszProofs.X86_64.ssz_encode_value.PubDispatchAccess

/-! Paired observations from the encoder entry through the six dispatch exits. -/
namespace Ssz.X86_64.ssz_encode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem matchDispatch {F Z C V A₁ A₂ B₁ B₂ D₁ D₂ E₁ E₂ G₁ G₂ H₁ H₂ : Prop}
    (kinds : ¬(C ∧ V))
    (left : ¬F ∧ C ∧ A₁ ∨ ¬F ∧ ¬C ∧ B₁ ∨ F ∧ Z ∧ D₁ ∨
      F ∧ ¬Z ∧ C ∧ E₁ ∨ F ∧ ¬Z ∧ V ∧ G₁ ∨ F ∧ ¬Z ∧ ¬C ∧ ¬V ∧ H₁)
    (right : ¬F ∧ C ∧ A₂ ∨ ¬F ∧ ¬C ∧ B₂ ∨ F ∧ Z ∧ D₂ ∨
      F ∧ ¬Z ∧ C ∧ E₂ ∨ F ∧ ¬Z ∧ V ∧ G₂ ∨ F ∧ ¬Z ∧ ¬C ∧ ¬V ∧ H₂) :
    (¬F ∧ C ∧ A₁ ∧ A₂) ∨ (¬F ∧ ¬C ∧ B₁ ∧ B₂) ∨ (F ∧ Z ∧ D₁ ∧ D₂) ∨
      (F ∧ ¬Z ∧ C ∧ E₁ ∧ E₂) ∨ (F ∧ ¬Z ∧ V ∧ G₁ ∧ G₂) ∨
        (F ∧ ¬Z ∧ ¬C ∧ ¬V ∧ H₁ ∧ H₂) := by
  tauto

/-- Pair the instruction observations and the resolved exit of each dispatch. -/
theorem two_dispatch : TwoDispatch := by
  intro e₁ e₂ m₁ m₂ a P
  obtain ⟨x₁, u₁, n₁, p₁, seq₁, exit₁⟩ := P.h₁.dispatch_instrs
  obtain ⟨x₂, u₂, n₂, p₂, seq₂, exit₂⟩ := P.h₂.dispatch_instrs
  have seq : x₁.map Prod.snd = x₂.map Prod.snd := by rw [seq₁, seq₂, P.slEq, P.ndEq]
  have len : n₂ = n₁ := by
    have eq := congrArg List.length seq
    simpa only [List.length_map, p₁.len, p₂.len] using eq.symm
  have SPsame : SP e₂ = SP e₁ := by unfold SP R; rw [P.E.rsp]
  refine ⟨u₁, u₂, Two.of_pieces P.E p₁.rp (p₂.rp.congr_len' len) ?_ ?_, ?_⟩
  · rw [seq₁, seq₂, dispatch_access P.h₁, dispatch_access P.h₂, P.E.rsp, SPsame, P.slEq]
  · rw [seq₁, seq₂, dispatch_calls, dispatch_calls]
  · rw [P.slEq, P.ndEq] at exit₂
    have disjoint : ¬((nd m₁ a).kind = kindContainer ∧ (nd m₁ a).kind = kindVector) :=
      fun ⟨hc, hv⟩ => absurd (hc.symm.trans hv) (by decide)
    rcases matchDispatch disjoint exit₁ exit₂ with
      ⟨hf, hk, ⟨_, a₁⟩, ⟨_, a₂⟩⟩ | ⟨hf, hk, ⟨_, a₁⟩, ⟨_, a₂⟩⟩ | ⟨hf, hs, ⟨_, a₁⟩, ⟨_, a₂⟩⟩ |
      ⟨hf, hs, hk, ⟨_, a₁⟩, ⟨_, a₂⟩⟩ | ⟨hf, hs, hv, ⟨_, a₁⟩, ⟨_, a₂⟩⟩ | ⟨hf, hs, hk, hv, ⟨_, a₁⟩, ⟨_, a₂⟩⟩
    · exact Or.inl ⟨hf, hk, a₁, a₂⟩
    · exact Or.inr (Or.inl ⟨hf, hk, a₁, a₂⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hf, hs, a₁, a₂⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hs, hk, a₁, a₂⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hs, hv, a₁, a₂⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, hs, hk, hv, a₁, a₂⟩))))

end Ssz.X86_64.ssz_encode_value
