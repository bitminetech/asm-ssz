import SszModels.ARM64.Decode

/-!
The words of `ssz_serialize_size` (text 4608 to 4864) and `ssz_serialize` (4880 to 5192):
`ZPlain`, the range of the step lemmas of `ZStep*` (copies of the `MerkleRecStep*`
lemmas over this range; none of these words is a relocation).
-/

namespace Ssz.ARM64.MerkleRec

def ZPlain (o : Nat) : Prop := 4608 ≤ o ∧ o < 5200 ∧ o % 4 = 0

instance (o : Nat) : Decidable (ZPlain o) := by unfold ZPlain; infer_instance

end Ssz.ARM64.MerkleRec
