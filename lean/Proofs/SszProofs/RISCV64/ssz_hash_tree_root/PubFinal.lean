import SszProofs.RISCV64.ssz_hash_tree_root.PubH
import SszProofs.RISCV64.MerkleRecPubMain

/-!
The closed `ssz_hash_tree_root.publicTrace` on RISC-V: `publicTrace_of` with the four equality
steps and the two-run induction `qp_all` from the four public steps.
-/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Ssz.Contract.HashTreeRoot

/-- **`ssz_hash_tree_root` public trace on RISC-V.** -/
theorem publicTrace : spec.PublicTrace machine :=
  publicTraceWith Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep
    Ssz.RISCV64.ssz_level_root.pub MerkleRec.prog_pub MerkleRec.sub_pub MerkleRec.leaf_pub

end Ssz.RISCV64.ssz_hash_tree_root
