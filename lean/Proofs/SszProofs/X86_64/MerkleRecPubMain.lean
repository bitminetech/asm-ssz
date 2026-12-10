import SszProofs.X86_64.MerkleRecMain
import SszProofs.X86_64.ssz_level_root.Pub
import SszProofs.X86_64.ssz_subtree_root.PubMain
import SszProofs.X86_64.ssz_level_leaf.Pub
import SszProofs.X86_64.ssz_progressive_root.Pub

/-!
The contracts' `PublicTrace` of the four mutually recursive Merkle functions: the two-run induction
`MerkleRec.jointPub` from the four proved public steps, each taking the equality joint `jointG`.
-/

namespace Ssz.X86_64.MerkleRec

theorem qp_all : ∀ n, QP n := jointPub (leaf_pub jointG) (sub_pub jointG) (prog_pub jointG) (root_pub jointG)

end Ssz.X86_64.MerkleRec

namespace Ssz.X86_64.ssz_level_root
theorem publicTrace : Ssz.Contract.LevelRoot.spec.PublicTrace
    (MerkleRec.Root.machineAt (Ssz.Contract.LevelRoot.spec.stackBound .x86_64)) :=
  publicTrace_of MerkleRec.qp_all
end Ssz.X86_64.ssz_level_root

namespace Ssz.X86_64.ssz_subtree_root
theorem publicTrace : Ssz.Contract.SubtreeRoot.spec.PublicTrace
    (MerkleRec.Sub.machineAt (Ssz.Contract.SubtreeRoot.spec.stackBound .x86_64)) :=
  publicTrace_of MerkleRec.qp_all
end Ssz.X86_64.ssz_subtree_root

namespace Ssz.X86_64.ssz_level_leaf
theorem publicTrace : Ssz.Contract.LevelLeaf.spec.PublicTrace
    (MerkleRec.Leaf.machineAt (Ssz.Contract.LevelLeaf.spec.stackBound .x86_64)) :=
  publicTrace_of MerkleRec.qp_all
end Ssz.X86_64.ssz_level_leaf

namespace Ssz.X86_64.ssz_progressive_root
theorem publicTrace : Ssz.Contract.ProgressiveRoot.spec.PublicTrace
    (MerkleRec.Prog.machineAt (Ssz.Contract.ProgressiveRoot.spec.stackBound .x86_64)) :=
  publicTrace_of MerkleRec.qp_all
end Ssz.X86_64.ssz_progressive_root
