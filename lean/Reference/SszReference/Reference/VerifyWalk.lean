import SszReference.Reference.HashPair
import SszReference.Layout.Status

/-!
Loop-level reference of `ssz_verify_merkle_proof`, one turn per branch node of the
assembly loop (asm/core/arm64/ssz.s, `ssz_verify_merkle_proof`).

Order, as the assembly checks it:
1. index 0: `NOT_A_GINDEX`;
2. depth = floor(log2 index) = 0 (index 1): `ROOT_HAS_NO_BRANCH`;
3. branch `count` other than the depth: `BRANCH_LENGTH`;
4. from the leaf, for level `k` from 0: when bit `k` of the index is 1 the branch node
   is the left child, `node := SHA-256(branch[k] || node)`, else
   `node := SHA-256(node || branch[k])`;
5. `valid` is 1 when the node equals `root`, else 0.

lean/Proofs/SszProofs/Reference/VerifyWalk.lean proves that `verifyWalk` equals
`Reference.verifyMerkleProof` when the leaf and every branch node are 32 bytes.
-/
namespace Ssz.Reference



/-- One loop turn at level `k`. -/
def verifyStep (index k : Nat) (node sibling : ByteArray) : ByteArray :=
  if index.testBit k then hashPair sibling node else hashPair node sibling

/-- The loop from level `k` over the remaining branch nodes. -/
def verifyClimb (index : Nat) : Nat → ByteArray → List ByteArray → ByteArray
  | _, node, [] => node
  | k, node, sibling :: rest => verifyClimb index (k + 1) (verifyStep index k node sibling) rest

/-- The loop-level reference: `valid` as 1 or 0, or the status of the refusal. -/
def verifyWalk (leaf : ByteArray) (branch : List ByteArray) (index : Nat) (root : ByteArray) : Except Nat Nat :=
  if index = 0 then .error Status.NOT_A_GINDEX
  else if Nat.log2 index = 0 then .error Status.ROOT_HAS_NO_BRANCH
  else if branch.length ≠ Nat.log2 index then .error Status.BRANCH_LENGTH
  else .ok (if verifyClimb index 0 leaf branch = root then 1 else 0)

end Ssz.Reference
