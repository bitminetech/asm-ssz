import SszModels.ARM64.Decode

/-!
The words of `ssz_deserialize_size` (text 3552 to 3976) and `ssz_deserialize` (3984 to
4700): `QPlain`, the range of the step lemmas of `QStep*` (copies of the `MerkleRecStep*`
lemmas over this range; none of these words is a relocation).
-/

namespace Ssz.ARM64.MerkleRec

def QPlain (o : Nat) : Prop := 3552 ≤ o ∧ o < 4700 ∧ o % 4 = 0

instance (o : Nat) : Decidable (QPlain o) := by unfold QPlain; infer_instance

end Ssz.ARM64.MerkleRec
