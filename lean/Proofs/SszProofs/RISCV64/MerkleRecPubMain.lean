import SszProofs.RISCV64.ssz_level_root.Pub
import SszProofs.RISCV64.ssz_level_leaf.Pub
import SszProofs.RISCV64.ssz_subtree_root.PubMain

/-! `Spec.PublicTrace` of the three recursive Merkle helpers on RISC-V, from the three two-run
steps (`root_pub`, `sub_pub`, `leaf_pub`) through the two-run induction (`MerkleRecPub2`). -/

namespace Ssz.RISCV64.ssz_level_root
/-- **`ssz_level_root` public trace** on RISC-V. -/
theorem publicTrace : Ssz.Contract.LevelRoot.spec.PublicTrace
    (MerkleRec.Root.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.publicTrace_root_of MerkleRec.root_pub MerkleRec.sub_pub MerkleRec.leaf_pub
end Ssz.RISCV64.ssz_level_root

namespace Ssz.RISCV64.ssz_subtree_root
/-- **`ssz_subtree_root` public trace** on RISC-V. -/
theorem publicTrace : Ssz.Contract.SubtreeRoot.spec.PublicTrace
    (MerkleRec.Sub.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.publicTrace_sub_of MerkleRec.root_pub MerkleRec.sub_pub MerkleRec.leaf_pub
end Ssz.RISCV64.ssz_subtree_root

namespace Ssz.RISCV64.ssz_level_leaf
/-- **`ssz_level_leaf` public trace** on RISC-V. -/
theorem publicTrace : Ssz.Contract.LevelLeaf.spec.PublicTrace
    (MerkleRec.Leaf.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.publicTrace_leaf_of MerkleRec.root_pub MerkleRec.sub_pub MerkleRec.leaf_pub
end Ssz.RISCV64.ssz_level_leaf

