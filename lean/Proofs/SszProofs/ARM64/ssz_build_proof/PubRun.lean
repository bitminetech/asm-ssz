import SszProofs.ARM64.ssz_build_proof.PubTrace

/-!
`ssz_build_proof` public trace: `Pr.rest` (the rest of both runs from the entries) and
`publicTrace_of_levels`: `spec.PublicTrace machineA` from the one open piece, the two-run
level loop `LevelsPair` (for every pass `P` and fuel `f`).

Open: `∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → ∀ P f, LevelsPair e₁ e₂ m₁ m₂ a P f`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The rest of both runs from the entries, from the level loop. -/
theorem Pr.rest (pr : Pr e₁ e₂ m₁ m₂ a) (L : ∀ P f, LevelsPair e₁ e₂ m₁ m₂ a P f) :
    RestTwo e₁ e₂ e₁.state e₂.state := by
  rcases pr.early with R | ⟨u₁, v₁, u₂, v₂, T0, S₁, S₂⟩
  · exact R
  have big₁ := S₁.big
  have big₂ := S₂.big
  have h0 : index m₁ a ≠ 0 := by have := S₁.two; omega
  obtain ⟨t₁, t₂, T1, a₁, a₂⟩ := pr.start S₁ S₂
  refine T0.rest (T1.rest ?_)
  obtain ⟨g₁, g₂, T2, O⟩ := pr.pass L big₁ big₂ h0 a₁ a₂
  refine T2.rest ?_
  cases hr : Ssz.Reference.proofLevels (descriptorAt m₁ a.type) m₁
      (Ssz.Layout.valueFuel (descriptorAt m₁ a.type)) (topL m₁ a) (index m₁ a) (dN m₁ a) with
  | error c =>
    rw [hr] at O
    obtain ⟨cg₁, cg₂, ra₁, ra₂⟩ := O
    exact pr.refuse_two cg₁ cg₂ ra₁ ra₂
  | ok nodes =>
    rw [hr] at O
    obtain ⟨⟨lv₁, w₁, i₁, s₁, c₁, pc₁⟩, ⟨lv₂, w₂, i₂, s₂, c₂, pc₂⟩⟩ := O
    rcases pr.pass70_zero big₁ big₂ h0 c₁ pc₁ c₂ pc₂ with R | ⟨v₁, v₂, T3, b₁, b₂⟩
    · exact R
    refine T3.rest ?_
    obtain ⟨g₁', g₂', T4, O'⟩ := pr.pass L big₁ big₂ h0 b₁ b₂
    refine T4.rest ?_
    rw [hr] at O'
    obtain ⟨⟨lv₁', w₁', i₁', s₁', c₁', pc₁'⟩, ⟨lv₂', w₂', i₂', s₂', c₂', pc₂'⟩⟩ := O'
    exact pr.pass70_one big₁ big₂ h0 c₁' pc₁' c₂' pc₂'

end

/-- **`ssz_build_proof` on ARM64: public trace**, from the two-run level loop. -/
theorem publicTrace_of_levels
    (L : ∀ {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}, Pr e₁ e₂ m₁ m₂ a → ∀ P f, LevelsPair e₁ e₂ m₁ m₂ a P f) :
    spec.PublicTrace machineA := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  obtain ⟨A₁, b8₁⟩ := adm_of adm₁
  obtain ⟨A₂, b8₂⟩ := adm_of adm₂
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have pr : Pr e₁ e₂ m₁ m₂ a :=
    ⟨he₁, he₂, A₁, A₂, b8₁, b8₂, pub.1, pub.2.1, pub.2.2.2.2.1, fun p hp => agree p hp (fun h => h)⟩
  obtain ⟨g₁, g₂, L₁, L₂, W₁, W₂, h⟩ := pr.rest (L pr)
  obtain ⟨-, rfl⟩ := w₁.unique W₁.1
  obtain ⟨-, rfl⟩ := w₂.unique W₂.1
  exact project_same pub h

end Ssz.ARM64.ssz_build_proof
