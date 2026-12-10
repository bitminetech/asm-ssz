import SszProofs.ARM64.MerkleRecMain
import SszProofs.ARM64.MerkleRecPub
import SszProofs.ARM64.ssz_level_root.Pub
import SszProofs.ARM64.ssz_progressive_root.Pub
import SszProofs.ARM64.ssz_subtree_root.PubMain
import SszProofs.ARM64.ssz_level_leaf.Pub

/-!
The contracts' `PublicTrace` of the four mutually recursive Merkle functions: the two-run
induction `MerkleRec.jointPub` from the four proved steps (`root_pub_of`, `progPub`, `sub_pub`,
`leaf_pub`), whose `EqualAt` hypotheses come from the tight forms of `MerkleRecMain`.
`qp_all : ∀ n, QP n` is the statement `ssz_hash_tree_root` and `ssz_build_proof` import.
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract

theorem qp_all : ∀ n, QP n :=
  jointPub (Ssz.ARM64.ssz_level_root.root_pub_of Ssz.ARM64.ssz_progressive_root.progStep
      Ssz.ARM64.ssz_subtree_root.subStep Ssz.ARM64.ssz_level_leaf.leafStep)
    Ssz.ARM64.ssz_progressive_root.progPub
    (sub_pub fun _ _ e' m' a' he _ adm => leaf_tight e' m' a' he adm)
    (leaf_pub fun _ _ e' m' a' he _ adm => root_tight e' m' a' he adm)

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.ssz_level_root

open Ssz.Contract Ssz.ARM64.Contract Ssz.ARM64.MerkleRec

theorem publicTrace : LevelRoot.spec.PublicTrace (machine LevelRoot.spec 1216 rootArgs) :=
  MerkleRec.publicTrace_root_of MerkleRec.qp_all

end Ssz.ARM64.ssz_level_root

namespace Ssz.ARM64.ssz_progressive_root

open Ssz.Contract Ssz.ARM64.Contract Ssz.ARM64.MerkleRec

theorem publicTrace : ProgressiveRoot.spec.PublicTrace (machine ProgressiveRoot.spec 1920 progArgs) :=
  MerkleRec.publicTrace_prog_of MerkleRec.qp_all

end Ssz.ARM64.ssz_progressive_root

namespace Ssz.ARM64.ssz_subtree_root

open Ssz.Contract Ssz.ARM64.Contract Ssz.ARM64.MerkleRec

theorem publicTrace : SubtreeRoot.spec.PublicTrace (machine SubtreeRoot.spec 1424 subArgs) :=
  MerkleRec.publicTrace_sub_of MerkleRec.qp_all

end Ssz.ARM64.ssz_subtree_root

namespace Ssz.ARM64.ssz_level_leaf

open Ssz.Contract Ssz.ARM64.Contract Ssz.ARM64.MerkleRec

theorem publicTrace : LevelLeaf.spec.PublicTrace (machine LevelLeaf.spec 976 leafArgs) :=
  MerkleRec.publicTrace_leaf_of MerkleRec.qp_all

end Ssz.ARM64.ssz_level_leaf
