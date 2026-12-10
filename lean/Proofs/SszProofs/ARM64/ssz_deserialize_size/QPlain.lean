import SszModels.ARM64.Decode

/-!
The words of `ssz_deserialize_size` (text 8496 to 8920) and `ssz_deserialize` (8928 to
9644): `QPlain`, the range of the step lemmas of `QStep*` (copies of the `MerkleRecStep*`
lemmas over this range; none of these words is a relocation).
-/

namespace Ssz.ARM64.MerkleRec

def QPlain (o : Nat) : Prop := 8496 ≤ o ∧ o < 9644 ∧ o % 4 = 0

instance (o : Nat) : Decidable (QPlain o) := by unfold QPlain; infer_instance

end Ssz.ARM64.MerkleRec
