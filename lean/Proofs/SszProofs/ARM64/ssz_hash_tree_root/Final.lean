import SszProofs.ARM64.ssz_hash_tree_root.TMain
import SszProofs.ARM64.ssz_hash_tree_root.Equal
import SszProofs.ARM64.ssz_level_root.Equal
import SszProofs.ARM64.ssz_subtree_root.Equal
import SszProofs.ARM64.ssz_level_leaf.Equal
import SszProofs.ARM64.ssz_progressive_root.Final

/-!
The closed `ssz_hash_tree_root.equal` on ARM64: `equal_of` with the four step lemmas.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Ssz.Contract Ssz.Contract.HashTreeRoot

/-- **`ssz_hash_tree_root` meets its contract on ARM64.** -/
theorem equal : spec.Equal .arm64 stepBound machineA :=
  equal_of (rootTight Ssz.ARM64.ssz_level_root.rootStep Ssz.ARM64.ssz_progressive_root.progStep
    Ssz.ARM64.ssz_subtree_root.subStep Ssz.ARM64.ssz_level_leaf.leafStep)

end Ssz.ARM64.ssz_hash_tree_root
