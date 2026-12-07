import SszProofs.ARM64.ssz_hash_tree_root.PTRoot.Pub
import SszProofs.ARM64.ssz_hash_tree_root.PTSub.PubMain
import SszProofs.ARM64.ssz_hash_tree_root.PTLeaf.Pub

/-!
The two-run induction of `ssz_level_root`, `ssz_subtree_root` and `ssz_level_leaf` at the
tight stack bounds with the narrow sets: `qpT_all` from `jointPubT` and the three steps.
-/

namespace Ssz.ARM64.MerkleRec

theorem qpT_all : ∀ n, QPT n := jointPubT root_pubT sub_pubT leaf_pubT

end Ssz.ARM64.MerkleRec
