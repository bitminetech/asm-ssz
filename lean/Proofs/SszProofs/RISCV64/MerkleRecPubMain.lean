import SszProofs.RISCV64.MerkleRecMain
import SszProofs.RISCV64.ssz_level_root.Pub
import SszProofs.RISCV64.ssz_level_leaf.Pub
import SszProofs.RISCV64.ssz_subtree_root.PubMain
import SszProofs.RISCV64.ssz_progressive_root.Pub

/-! `Spec.PublicTrace` of the four recursive Merkle functions on RISC-V, from the four two-run steps
(`ssz_level_root.pub`, `prog_pub`, `sub_pub`, `leaf_pub`) and the four equality steps through the two-run
induction (`MerkleRecPub2.publicTrace_*_of`). -/

namespace Ssz.RISCV64.ssz_level_root
/-- **`ssz_level_root` public trace** on RISC-V. -/
theorem publicTrace : Ssz.Contract.LevelRoot.spec.PublicTrace
    (MerkleRec.Root.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.publicTrace_root_of rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep
    pub MerkleRec.prog_pub MerkleRec.sub_pub MerkleRec.leaf_pub
end Ssz.RISCV64.ssz_level_root

namespace Ssz.RISCV64.ssz_progressive_root
/-- **`ssz_progressive_root` public trace** on RISC-V. -/
theorem publicTrace : Ssz.Contract.ProgressiveRoot.spec.PublicTrace
    (MerkleRec.Prog.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.publicTrace_prog_of Ssz.RISCV64.ssz_level_root.rootStep progStep
    Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep
    Ssz.RISCV64.ssz_level_root.pub MerkleRec.prog_pub MerkleRec.sub_pub MerkleRec.leaf_pub
end Ssz.RISCV64.ssz_progressive_root

namespace Ssz.RISCV64.ssz_subtree_root
/-- **`ssz_subtree_root` public trace** on RISC-V. -/
theorem publicTrace : Ssz.Contract.SubtreeRoot.spec.PublicTrace
    (MerkleRec.Sub.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.publicTrace_sub_of Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    subStep Ssz.RISCV64.ssz_level_leaf.leafStep
    Ssz.RISCV64.ssz_level_root.pub MerkleRec.prog_pub MerkleRec.sub_pub MerkleRec.leaf_pub
end Ssz.RISCV64.ssz_subtree_root

namespace Ssz.RISCV64.ssz_level_leaf
/-- **`ssz_level_leaf` public trace** on RISC-V. -/
theorem publicTrace : Ssz.Contract.LevelLeaf.spec.PublicTrace
    (MerkleRec.Leaf.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.publicTrace_leaf_of Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    Ssz.RISCV64.ssz_subtree_root.subStep leafStep
    Ssz.RISCV64.ssz_level_root.pub MerkleRec.prog_pub MerkleRec.sub_pub MerkleRec.leaf_pub
end Ssz.RISCV64.ssz_level_leaf
