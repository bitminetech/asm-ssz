import SszModels.ARM64.Decode

/-!
The words of `ssz_hash_tree_root` (text 2256 to 2540) and `ssz_build_proof` (3376 to
4504): `HPlain`, the range of the step lemmas of `HStep*` (copies of the `MerkleRecStep*`
lemmas over this range; none of these words is a relocation).
-/

namespace Ssz.ARM64.MerkleRec

def HPlain (o : Nat) : Prop := 2256 ≤ o ∧ o < 4504 ∧ o % 4 = 0

instance (o : Nat) : Decidable (HPlain o) := by unfold HPlain; infer_instance

end Ssz.ARM64.MerkleRec
