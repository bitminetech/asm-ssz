import SszProofs.ARM64.ssz_build_proof.PubCallP2
import SszProofs.Reference.FrameProof

/-! `ssz_build_proof` public trace: the spine root is the same in both runs (`spRoot_two`). -/
namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem spRoot_two {i : Nat} {s : SlotRef} (SA : SlotAgree m₁ m₂ a.type i s) (lo dp : Nat) :
    Ssz.Reference.proofSpineRoot (descriptorAt m₂ a.type) m₂ (refL m₂ a i s) lo dp =
      Ssz.Reference.proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) lo dp := by
  rw [refL_two SA]
  exact Ssz.Proofs.Reference.Frame.proofSpineRoot_frame SA ⟨SA.slot, Or.inl rfl⟩ lo dp

end

end Ssz.ARM64.ssz_build_proof
