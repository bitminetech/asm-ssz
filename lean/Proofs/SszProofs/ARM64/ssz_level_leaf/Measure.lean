import SszProofs.ARM64.MerkleRecBridge
import SszProofs.Reference.CallSiteProgressiveMeasure

/-!
`measure4` of a descriptor read from two memories that agree on the descriptor bytes
(the four function measure of the joint induction; `MerkleRecBridge.measure_agree` for three).
-/

namespace Ssz.ARM64.ssz_level_leaf

open Crypto.Baseline Ssz.Layout Ssz.ARM64.MerkleRec Ssz.Contract Ssz.Contract.L0 Ssz.ARM64.Contract
  Ssz.Proofs.Reference.Frame

theorem measure4_agree {m m' : Memory} {d : Nat} (hv : DescriptorValid m d)
    (ha : AgreeOn (descriptorBytes m d) m m') (i : Nat) (f : Ssz.Proofs.Reference.CallSite.MeasureP.Fn4) :
    Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt m' d) i f =
      Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt m d) i f := by
  unfold Ssz.Proofs.Reference.CallSite.MeasureP.measure4; rw [workNeed_agree hv ha]

end Ssz.ARM64.ssz_level_leaf
