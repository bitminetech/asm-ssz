import SszReference.Reference.Adapter
import EthLib.Serialization.Ssz.Merkle.Verify

/-!
Adapter of the L2 function `ssz_verify_merkle_proof` onto the unchanged
EthLib `verifyMerkleProof`.
-/
namespace Ssz.Reference

/-- The reference: `valid` as 1 or 0, or the status of the refusal. -/
def verifyMerkleProof (leaf : ByteArray) (branch : List ByteArray) (gindex : Nat)
    (root : ByteArray) : Except Nat Nat :=
  (withCodes (EthLib.Serialization.Ssz.verifyMerkleProof leaf branch gindex root)).map
    fun valid => if valid then 1 else 0

end Ssz.Reference
