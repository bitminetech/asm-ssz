import SszProofs.X86_64.ssz_level_leaf.Pub
import SszProofs.X86_64.ssz_subtree_root.PubMain
import SszProofs.X86_64.ssz_level_root.Pub

/-! `publicTrace` of the three recursive Merkle helpers on x86-64.

The two-run joint induction `jointPub` takes the three two-run steps `leaf_pub`
(ssz_level_leaf/Pub.lean), `sub_pub` (ssz_subtree_root/PubMain.lean) and `root_pub`
(ssz_level_root/Pub.lean); `publicTrace_of` (MerkleRecPub2.lean) lifts it to each contract's
`PublicTrace` at the contract stack bound. -/

namespace Ssz.X86_64.ssz_level_leaf
open Ssz.Contract MerkleRec

theorem publicTrace : LevelLeaf.spec.PublicTrace (Leaf.machineAt (LevelLeaf.spec.stackBound .x86_64)) :=
  publicTrace_of (jointPub leaf_pub sub_pub root_pub)

end Ssz.X86_64.ssz_level_leaf

namespace Ssz.X86_64.ssz_subtree_root
open Ssz.Contract MerkleRec

theorem publicTrace : SubtreeRoot.spec.PublicTrace (Sub.machineAt (SubtreeRoot.spec.stackBound .x86_64)) :=
  publicTrace_of (jointPub leaf_pub sub_pub root_pub)

end Ssz.X86_64.ssz_subtree_root

namespace Ssz.X86_64.ssz_level_root
open Ssz.Contract MerkleRec

theorem publicTrace : LevelRoot.spec.PublicTrace (Root.machineAt (LevelRoot.spec.stackBound .x86_64)) :=
  publicTrace_of (jointPub leaf_pub sub_pub root_pub)

end Ssz.X86_64.ssz_level_root
