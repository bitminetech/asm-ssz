import SszProofs.ARM64.ssz_build_proof.PubEarly

/-!
`ssz_build_proof` public trace: SETUP_CTX of both runs (`Pr.start`), from the setup states to
label 30 of pass 0; the events are `setTr`, equal by `Vals`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- SETUP_CTX of both runs: label 30 of pass 0. -/
theorem Pr.start (pr : Pr e₁ e₂ m₁ m₂ a) {u₁ v₁ u₂ v₂ : State} (S₁ : AtSetup e₁ m₁ a u₁ v₁)
    (S₂ : AtSetup e₂ m₂ a u₂ v₂) :
    ∃ t₁ t₂, Two e₁ e₂ v₁ t₁ v₂ t₂ ∧ At30 e₁ m₁ a 0 t₁ ∧ At30 e₂ m₂ a 0 t₂ := by
  obtain ⟨t₁, s₁, a₁⟩ := _root_.Ssz.ARM64.ssz_build_proof.start pr.he₁ pr.A₁ S₁
  obtain ⟨t₂, s₂, a₂⟩ := _root_.Ssz.ARM64.ssz_build_proof.start pr.he₂ pr.A₂ S₂
  rw [pr.vals.setTr_eq] at s₂
  exact ⟨t₁, t₂, Two.of_eq s₁ s₂, a₁, a₂⟩

end

end Ssz.ARM64.ssz_build_proof
