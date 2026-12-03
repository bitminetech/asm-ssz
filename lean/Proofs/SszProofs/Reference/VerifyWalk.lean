import SszReference.Reference.VerifyWalk
import SszReference.Contract.ssz_verify_merkle_proof

/-!
The loop-level reference `Reference.verifyWalk` equals `Reference.verifyMerkleProof`
when the leaf and every branch node are 32 bytes (`verifyWalk_eq`), which every
contract input is, so the contract result of `ssz_verify_merkle_proof` can be stated
through the loop (`result_iff_walk`).
-/
namespace Ssz.Proofs.Reference.VerifyWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem byteArray_beq (a b : ByteArray) : (a == b) = decide (a = b) := by
  obtain ⟨da⟩ := a
  obtain ⟨db⟩ := b
  by_cases h : da = db
  · subst h; rw [decide_eq_true rfl]; show (da == da) = true; simp
  · have : (ByteArray.mk da == ByteArray.mk db) = false := by
      show (da == db) = false
      simp [h]
    rw [this]
    simp [h]

/-- EthLib's climb is the assembly loop. -/
theorem climb_eq (index : Nat) : ∀ (sibs : List ByteArray) (k : Nat) (node : ByteArray),
    (EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => combineM EthLib.Cryptography.Hash.Sha256.hash)
      ⟨k, index >>> k⟩ node sibs).run = verifyClimb index k node sibs
  | [], k, node => rfl
  | s :: rest, k, node => by
    simp only [EthLib.Cryptography.Merkle.climb, verifyClimb]
    have hp : EthLib.Cryptography.Merkle.Position.parent ⟨k, index >>> k⟩ = ⟨k + 1, index >>> (k + 1)⟩ := by
      simp [EthLib.Cryptography.Merkle.Position.parent, Nat.shiftRight_succ]
    have hs : (EthLib.Cryptography.Merkle.ordered ⟨k, index >>> k⟩ node s) =
        if index.testBit k then (s, node) else (node, s) := by
      unfold EthLib.Cryptography.Merkle.ordered EthLib.Cryptography.Merkle.Position.isLeft
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases h : index / 2 ^ k % 2 = 0
      · simp [h, Nat.one_and_eq_mod_two]
      · have h1 : index / 2 ^ k % 2 = 1 := by omega
        simp [h1, Nat.one_and_eq_mod_two]
    rw [← climb_eq index rest (k + 1), ← hp]
    unfold verifyStep
    rw [hs]
    split <;> rfl

theorem checkChunk_ok (x : ByteArray) (h : x.size = 32) : checkChunk x = .ok () := by
  obtain ⟨d⟩ := x
  simp only [ByteArray.size] at h
  simp [checkChunk, toChunk, EthLib.Base.exactBytes, EthLib.Base.exactArray, EthLib.Base.exactArray?, h,
    bytesPerChunk, Except.map]

theorem checkChunks_ok : ∀ (xs : List ByteArray), (∀ x ∈ xs, x.size = 32) → checkChunks xs = .ok ()
  | [], _ => rfl
  | x :: xs, h => by
    simp only [checkChunks, checkChunk_ok x (h x (by simp)), bind, Except.bind]
    exact checkChunks_ok xs (fun y hy => h y (by simp [hy]))

/-- With 32-byte nodes, the loop-level reference is the reference. -/
theorem verifyWalk_eq (leaf : ByteArray) (branch : List ByteArray) (index : Nat) (root : ByteArray)
    (hl : leaf.size = 32) (hb : ∀ x ∈ branch, x.size = 32) :
    verifyWalk leaf branch index root = Ssz.Reference.verifyMerkleProof leaf branch index root := by
  unfold verifyWalk Ssz.Reference.verifyMerkleProof EthLib.Serialization.Ssz.verifyMerkleProof calculateMerkleRoot
    calculateMerkleRootUnchecked gindexLength gindexDepth
  by_cases h0 : index = 0
  · simp [h0, bind, Except.bind, withCodes, codeOf, Status.statusOfErr, Except.map]
  by_cases h1 : Nat.log2 index = 0
  · simp [h0, h1, bind, Except.bind, withCodes, codeOf, Status.statusOfErr, Except.map,
      show ¬index < 1 by omega]
  by_cases h2 : branch.length = Nat.log2 index
  · simp [h0, h1, h2, bind, Except.bind, withCodes, Except.map, show ¬index < 1 by omega, pure,
      Except.pure, checkChunk_ok leaf hl, checkChunks_ok branch hb, byteArray_beq]
    unfold climbBranch climbBranchM
    rw [climb_eq index branch 0 leaf]
  · simp [h0, h1, h2, bind, Except.bind, withCodes, codeOf, Status.statusOfErr, Except.map,
      show ¬index < 1 by omega, throw, throwThe, MonadExceptOf.throw]

theorem rootAt_size (m : Memory) (a : Nat) : (rootAt m a).size = 32 := bytesAt_size m a 32

theorem branchNodes_size (m : Memory) (a : Nat) : ∀ x ∈ branchNodes m a, x.size = 32 := by
  intro x hx
  simp only [branchNodes, List.mem_map] at hx
  obtain ⟨k, _, rfl⟩ := hx
  exact bytesAt_size _ _ _

/-- The contract result of `ssz_verify_merkle_proof` through the loop-level reference. -/
theorem result_iff_walk (m : Memory) (a : Contract.VerifyMerkleProof.Args) (status : Nat) (m' : Memory) :
    Contract.VerifyMerkleProof.spec.result m a status m' ↔
      match verifyWalk (rootAt m a.leaf) (branchNodes m a.branch) (gindexAt m a.gindex) (rootAt m a.root) with
      | .ok v => status = Status.OK ∧ u64At m' a.valid = v
      | .error c => status = c ∧ SameBytes m m' a.valid 8 := by
  have href : Contract.VerifyMerkleProof.reference m a =
      verifyWalk (rootAt m a.leaf) (branchNodes m a.branch) (gindexAt m a.gindex) (rootAt m a.root) := by
    unfold Contract.VerifyMerkleProof.reference
    rw [verifyWalk_eq _ _ _ _ (rootAt_size m a.leaf) (branchNodes_size m a.branch)]
  simp only [Contract.VerifyMerkleProof.spec, Contract.VerifyMerkleProof.result]
  rw [href]
  cases verifyWalk (rootAt m a.leaf) (branchNodes m a.branch) (gindexAt m a.gindex) (rootAt m a.root) <;>
    exact Iff.rfl

end Ssz.Proofs.Reference.VerifyWalk
