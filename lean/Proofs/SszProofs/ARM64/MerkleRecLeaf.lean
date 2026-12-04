import SszProofs.ARM64.ssz_level_leaf.Equal

/-!
The joint induction with the step of `ssz_level_leaf` proved: `ssz_level_root` against
its contract, conditional only on the step of `ssz_subtree_root`.
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract

theorem equal_root_of_sub (subStep : SubStep) :
    LevelRoot.spec.Equal .arm64 stRoot (machine LevelRoot.spec 5760 rootArgs) :=
  equal_root_of subStep Ssz.ARM64.ssz_level_leaf.leafStep

end Ssz.ARM64.MerkleRec
