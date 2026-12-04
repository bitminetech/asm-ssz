import SszModels.ARM64.Decode

/-!
The words of `ssz_serialize_size` (text 928 to 1180) and `ssz_serialize` (1184 to 1492):
`ZPlain`, the range of the step lemmas of `ZStep*` (copies of the `MerkleRecStep*`
lemmas over this range; none of these words is a relocation).
-/

namespace Ssz.ARM64.MerkleRec

def ZPlain (o : Nat) : Prop := 928 ≤ o ∧ o < 1496 ∧ o % 4 = 0

instance (o : Nat) : Decidable (ZPlain o) := by unfold ZPlain; infer_instance

end Ssz.ARM64.MerkleRec
