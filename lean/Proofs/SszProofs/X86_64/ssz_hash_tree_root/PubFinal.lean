import SszProofs.X86_64.ssz_hash_tree_root.Pub
import SszProofs.X86_64.MerkleRecPubMain

/-! The closed `publicTrace` of `ssz_hash_tree_root` on x86-64: `publicTrace_of` with the two-run
joint induction `MerkleRec.qp_all`. -/
namespace Ssz.X86_64.ssz_hash_tree_root

/-- **`ssz_hash_tree_root` on x86-64: public trace.** -/
theorem publicTrace : Ssz.Contract.HashTreeRoot.spec.PublicTrace alignedMachine :=
  publicTrace_of MerkleRec.qp_all

end Ssz.X86_64.ssz_hash_tree_root
