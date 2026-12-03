import SszProofs.ARM64.ssz_level_root.Pub
import SszProofs.ARM64.ssz_subtree_root.PubMain
import SszProofs.ARM64.ssz_level_leaf.Pub

/-!
The contracts' `PublicTrace` of the three mutually recursive Merkle helpers: the
two-run induction `MerkleRec.jointPub` from its three proved steps `root_pub`,
`sub_pub` and `leaf_pub`.
-/

namespace Ssz.ARM64.MerkleRec

theorem qp_all : ∀ n, QP n := jointPub root_pub sub_pub leaf_pub

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.ssz_level_root

open Ssz.Contract Ssz.ARM64.Contract Ssz.ARM64.MerkleRec

theorem publicTrace : LevelRoot.spec.PublicTrace (machine LevelRoot.spec 5760 rootArgs) :=
  MerkleRec.publicTrace_root_of MerkleRec.qp_all

end Ssz.ARM64.ssz_level_root

namespace Ssz.ARM64.ssz_subtree_root

open Ssz.Contract Ssz.ARM64.Contract Ssz.ARM64.MerkleRec

theorem publicTrace : SubtreeRoot.spec.PublicTrace (machine SubtreeRoot.spec 5920 subArgs) :=
  MerkleRec.publicTrace_sub_of MerkleRec.qp_all

end Ssz.ARM64.ssz_subtree_root

namespace Ssz.ARM64.ssz_level_leaf

open Ssz.Contract Ssz.ARM64.Contract Ssz.ARM64.MerkleRec

theorem publicTrace : LevelLeaf.spec.PublicTrace (machine LevelLeaf.spec 5536 leafArgs) :=
  MerkleRec.publicTrace_leaf_of MerkleRec.qp_all

end Ssz.ARM64.ssz_level_leaf
