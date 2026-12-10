import SszModels.ARM64.Decode

/-!
The words of `ssz_serialize_size` (text 5856 to 6112) and `ssz_serialize` (6128 to 6440):
`ZPlain`, the range of the step lemmas of `ZStep*` (copies of the `MerkleRecStep*`
lemmas over this range; none of these words is a relocation).
-/

namespace Ssz.ARM64.MerkleRec

def ZPlain (o : Nat) : Prop := 5856 ≤ o ∧ o < 6448 ∧ o % 4 = 0

instance (o : Nat) : Decidable (ZPlain o) := by unfold ZPlain; infer_instance

end Ssz.ARM64.MerkleRec
