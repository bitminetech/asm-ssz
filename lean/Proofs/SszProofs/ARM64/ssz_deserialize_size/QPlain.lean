import SszModels.ARM64.Decode

/-!
The words of `ssz_deserialize_size` (text 7248 to 7672) and `ssz_deserialize` (7680 to
8396): `QPlain`, the range of the step lemmas of `QStep*` (copies of the `MerkleRecStep*`
lemmas over this range; none of these words is a relocation).
-/

namespace Ssz.ARM64.MerkleRec

def QPlain (o : Nat) : Prop := 7248 ≤ o ∧ o < 8396 ∧ o % 4 = 0

instance (o : Nat) : Decidable (QPlain o) := by unfold QPlain; infer_instance

end Ssz.ARM64.MerkleRec
