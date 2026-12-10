import SszProofs.ARM64.ssz_hash_tree_root.Final
import SszProofs.ARM64.ssz_hash_tree_root.Pub
import SszProofs.ARM64.MerkleRecPubMain

/-!
The closed `ssz_hash_tree_root.publicTrace` on ARM64: `publicTrace_of` with the tight
`ssz_level_root` equal and the joint public trace induction `MerkleRec.qp_all`.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Ssz.Contract Ssz.Contract.HashTreeRoot

/-- **`ssz_hash_tree_root` on ARM64: public trace.** -/
theorem publicTrace : spec.PublicTrace machineA :=
  publicTrace_of (rootTight Ssz.ARM64.ssz_level_root.rootStep Ssz.ARM64.ssz_progressive_root.progStep
    Ssz.ARM64.ssz_subtree_root.subStep Ssz.ARM64.ssz_level_leaf.leafStep) Ssz.ARM64.MerkleRec.qp_all

end Ssz.ARM64.ssz_hash_tree_root
