import SszProofs.RISCV64.ssz_hash_tree_root.Main
import SszProofs.RISCV64.MerkleRecMain

/-!
The closed `ssz_hash_tree_root.equal` on RISC-V: `equalWith` with the four step lemmas.
-/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Ssz.Contract.HashTreeRoot

/-- **`ssz_hash_tree_root` meets its contract on RISC-V.** -/
theorem equal : spec.Equal .riscv64 stepBound machine :=
  equalWith Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
    Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep

end Ssz.RISCV64.ssz_hash_tree_root
