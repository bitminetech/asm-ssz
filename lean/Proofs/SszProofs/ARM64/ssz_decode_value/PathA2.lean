import SszProofs.ARM64.ssz_decode_value.PathA
import SszProofs.Reference.DecodeRequests

/-!
Group (a): `path_a : PathA stB`, with `NestFit` from the reference lemma
`DecodeRequests.nest_fit`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.Contract.DecodeValue

theorem nestFit : NestFit := fun m a he hpl => Ssz.Proofs.Reference.DecodeRequests.nest_fit m a he hpl

/-- **Group (a)**. -/
theorem path_a : PathA stB := path_a_fit nestFit

end Ssz.ARM64.ssz_decode_value
