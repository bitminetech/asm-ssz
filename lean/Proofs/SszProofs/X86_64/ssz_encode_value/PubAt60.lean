import SszProofs.X86_64.ssz_encode_value.PubTwoDef

/-! Paired branch selection at label 60. -/
namespace Ssz.X86_64.ssz_encode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem at60_calls (link : Link) (s : Cpu) (size : Nat) :
    Machine.calls link (observe s (at60Code size)) = [] := by
  by_cases h : size = 0 <;> simp only [at60Code, h, if_true, if_false] <;> rfl

private theorem matchBranches {Z K A₁ A₂ B₁ B₂ C₁ C₂ : Prop}
    (left : Z ∧ A₁ ∨ ¬Z ∧ K ∧ B₁ ∨ ¬Z ∧ ¬K ∧ C₁)
    (right : Z ∧ A₂ ∨ ¬Z ∧ K ∧ B₂ ∨ ¬Z ∧ ¬K ∧ C₂) :
    (Z ∧ A₁ ∧ A₂) ∨ (¬Z ∧ K ∧ B₁ ∧ B₂) ∨ (¬Z ∧ ¬K ∧ C₁ ∧ C₂) := by
  tauto

theorem two_at60 : TwoAt60 := by
  intro e₁ e₂ m₁ m₂ a P ee c A hee u₁ u₂ L₁ L₂
  have hee₂ : ee < (D m₂ a).nodesCount := by rw [P.desc.nodesCount]; exact hee
  have child := P.nodeRec hee
  obtain ⟨x₁, t₁, n₁, piece₁, code₁, access₁, exit₁⟩ := P.h₁.at60_observed hee L₁
  obtain ⟨x₂, t₂, n₂, piece₂, code₂, access₂, exit₂⟩ := P.h₂.at60_observed hee₂ L₂
  have seq : x₁.map Prod.snd = x₂.map Prod.snd := by rw [code₁, code₂, child]
  have len : n₂ = n₁ := by
    have eq := congrArg List.length seq
    simpa only [List.length_map, piece₁.len, piece₂.len] using eq.symm
  refine ⟨t₁, t₂, Two.of_pieces P.E piece₁.rp (piece₂.rp.congr_len' len) ?_ ?_, ?_⟩
  · rw [access₁, access₂, P.nodeAddrEq, child]
  · rw [code₁, code₂, at60_calls, at60_calls]
  · rw [child] at exit₂
    rcases matchBranches exit₁ exit₂ with
      ⟨hs, ⟨_, A₁⟩, ⟨_, A₂⟩⟩ | ⟨hs, hk, ⟨_, A₁⟩, ⟨_, A₂⟩⟩ | ⟨hs, hk, ⟨_, A₁⟩, ⟨_, A₂⟩⟩
    · exact Or.inl ⟨hs, A₁, A₂⟩
    · exact Or.inr (Or.inl ⟨hs, hk, A₁, A₂⟩)
    · exact Or.inr (Or.inr ⟨hs, hk, A₁, A₂⟩)

end Ssz.X86_64.ssz_encode_value
