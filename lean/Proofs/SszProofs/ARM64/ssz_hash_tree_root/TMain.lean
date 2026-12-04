import SszProofs.ARM64.ssz_hash_tree_root.CallR2
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Equal
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Equal

/-!
`RootTight`: `ssz_level_root` under the tight stack bound `rootT`, from the joint
induction at the tight bounds (`jointT`) with the three steps restated at those bounds.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Ssz.ARM64.MerkleRec

theorem rootTight : RootTight := fun e m a he adm =>
  (jointT Ssz.ARM64.ssz_subtree_root.T.subStep Ssz.ARM64.ssz_level_leaf.T.leafStep _).1 e m a he
    (Nat.lt_succ_self _) adm

end Ssz.ARM64.ssz_hash_tree_root
