import SszProofs.ARM64.ssz_hash_tree_root.CallR2
import SszProofs.ARM64.MerkleRec

/-!
`RootTight`: `ssz_level_root` under the tight stack bound `tR`, from the joint induction
`MerkleRec.joint` of the four members (`ssz_level_root`, `ssz_progressive_root`,
`ssz_subtree_root`, `ssz_level_leaf`) at the tight bounds, given the four step lemmas.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Ssz.ARM64.MerkleRec

theorem rootTight (rootStep : RootStep) (progStep : ProgStep) (subStep : SubStep) (leafStep : LeafStep) :
    RootTight := fun e m a he adm =>
  (joint rootStep progStep subStep leafStep _).1 e m a he (Nat.lt_succ_self _) adm

end Ssz.ARM64.ssz_hash_tree_root
