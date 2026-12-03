import SszReference.Reference.VerifyMerkleProof
import SszReference.Reference.HashPair
import SszReference.Layout.Status
import SszReference.Reference.VerifyWalk

/-!
The reference of `ssz_verify_merkle_proof` in the shape of the assembly loop.

`climbN g leaf branch k` is the node after `k` levels: level `k` joins the
node with branch node `k`, the branch node on the left when bit `k` of `g` is
set. `climb_drop` ties it to EthLib's `climbBranch` for every `k`, and
`reference_eq` gives `Ssz.Reference.verifyMerkleProof` by cases: the three
refusals in the order the assembly checks them, then the comparison of
`climbN` after all levels with the root.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open EthLib.Serialization.Ssz

/-- One level: the node and the branch node, ordered by bit `k` of `g`. -/
def stepNode (g k : Nat) (cur sib : ByteArray) : ByteArray :=
  if g.testBit k then Ssz.Reference.hashPair sib cur else Ssz.Reference.hashPair cur sib

/-- The node after `k` levels. -/
def climbN (g : Nat) (leaf : ByteArray) (branch : List ByteArray) : Nat → ByteArray
  | 0 => leaf
  | k + 1 => stepNode g k (climbN g leaf branch k) (branch.getD k ByteArray.empty)

theorem climbN_succ (g : Nat) (leaf : ByteArray) (branch : List ByteArray) (k : Nat) :
    climbN g leaf branch (k + 1) = stepNode g k (climbN g leaf branch k) (branch.getD k ByteArray.empty) := rfl

theorem climbBranch_nil (g k : Nat) (cur : ByteArray) : climbBranch g k cur [] = cur := rfl

theorem testBit_shift (g k : Nat) : g.testBit k = !decide ((g >>> k) % 2 = 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : g / 2 ^ k % 2 = 0 <;> simp [h]
  omega

theorem climbBranch_cons (g k : Nat) (cur b : ByteArray) (rest : List ByteArray) :
    climbBranch g k cur (b :: rest) = climbBranch g (k + 1) (stepNode g k cur b) rest := by
  unfold climbBranch climbBranchM
  rw [EthLib.Cryptography.Merkle.climb]
  have hp : (⟨k, g >>> k⟩ : EthLib.Cryptography.Merkle.Position).parent = ⟨k + 1, g >>> (k + 1)⟩ := by
    simp only [EthLib.Cryptography.Merkle.Position.parent, Nat.shiftRight_succ]
  simp only [hp]
  congr 2
  simp only [EthLib.Cryptography.Merkle.ordered, EthLib.Cryptography.Merkle.Position.isLeft, stepNode,
    testBit_shift, combineM, Ssz.Reference.hashPair]
  by_cases h : (g >>> k) % 2 = 0 <;> simp [h] <;> rfl

theorem climb_drop (g : Nat) (leaf : ByteArray) (branch : List ByteArray) :
    ∀ k, k ≤ branch.length → climbBranch g 0 leaf branch = climbBranch g k (climbN g leaf branch k) (branch.drop k)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [climb_drop g leaf branch k (by omega), List.drop_eq_getElem_cons (by omega), climbBranch_cons,
      climbN_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem climb_all (g : Nat) (leaf : ByteArray) (branch : List ByteArray) :
    climbBranch g 0 leaf branch = climbN g leaf branch branch.length := by
  rw [climb_drop g leaf branch branch.length (Nat.le_refl _), List.drop_length, climbBranch_nil]

theorem checkChunk_ok (node : ByteArray) (h : node.size = 32) : checkChunk node = .ok () := by
  have h' : node.data.size = 32 := h
  simp [checkChunk, toChunk, EthLib.Base.exactBytes, EthLib.Base.exactArray, EthLib.Base.exactArray?, h',
    Except.map]

theorem checkChunks_ok (nodes : List ByteArray) (h : ∀ b ∈ nodes, b.size = 32) : checkChunks nodes = .ok () := by
  induction nodes with
  | nil => rfl
  | cons b rest ih =>
    simp only [checkChunks, checkChunk_ok b (h b (by simp)), ih (fun c hc => h c (by simp [hc]))]
    rfl

theorem beq_bytes (a b : ByteArray) : (a == b) = decide (a = b) := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  by_cases h : a = b
  · subst h
    simp only [decide_true]
    show (a == a) = true
    simp
  · have : (⟨a⟩ : ByteArray) ≠ ⟨b⟩ := fun e => h (by cases e; rfl)
    simp only [this, decide_false]
    show (a == b) = false
    simp [h]

/-! ## The loop-level reference `Ssz.Reference.verifyWalk` -/

theorem stepNode_eq (g k : Nat) (cur sib : ByteArray) : stepNode g k cur sib = Ssz.Reference.verifyStep g k cur sib := rfl

theorem walk_drop (g : Nat) (leaf : ByteArray) (branch : List ByteArray) :
    ∀ k, k ≤ branch.length →
      Ssz.Reference.verifyClimb g 0 leaf branch = Ssz.Reference.verifyClimb g k (climbN g leaf branch k) (branch.drop k)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [walk_drop g leaf branch k (by omega), List.drop_eq_getElem_cons (by omega), Ssz.Reference.verifyClimb,
      climbN_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, stepNode_eq]

/-- The assembly loop after all levels is `verifyClimb` of the walk reference. -/
theorem climbN_walk (g : Nat) (leaf : ByteArray) (branch : List ByteArray) :
    climbN g leaf branch branch.length = Ssz.Reference.verifyClimb g 0 leaf branch := by
  rw [walk_drop g leaf branch branch.length (Nat.le_refl _), List.drop_length]; rfl

/-- `verifyWalk` in the terms of `climbN`. -/
theorem walk_eq (leaf root : ByteArray) (branch : List ByteArray) (g : Nat) :
    Ssz.Reference.verifyWalk leaf branch g root =
      if g = 0 then .error Ssz.Status.NOT_A_GINDEX
      else if Nat.log2 g = 0 then .error Ssz.Status.ROOT_HAS_NO_BRANCH
      else if branch.length ≠ Nat.log2 g then .error Ssz.Status.BRANCH_LENGTH
      else .ok (if climbN g leaf branch branch.length = root then 1 else 0) := by
  rw [climbN_walk]; rfl

/-- The reference by cases, in the order of the assembly. -/
theorem reference_eq (leaf root : ByteArray) (branch : List ByteArray) (g : Nat) (hleaf : leaf.size = 32)
    (hbranch : ∀ b ∈ branch, b.size = 32) :
    Ssz.Reference.verifyMerkleProof leaf branch g root =
      if g = 0 then .error Ssz.Status.NOT_A_GINDEX
      else if Nat.log2 g = 0 then .error Ssz.Status.ROOT_HAS_NO_BRANCH
      else if branch.length ≠ Nat.log2 g then .error Ssz.Status.BRANCH_LENGTH
      else .ok (if climbN g leaf branch branch.length = root then 1 else 0) := by
  by_cases h0 : g = 0
  · subst h0
    rfl
  rw [if_neg h0]
  unfold Ssz.Reference.verifyMerkleProof EthLib.Serialization.Ssz.verifyMerkleProof calculateMerkleRoot
    calculateMerkleRootUnchecked gindexLength gindexDepth
  have h0' : ¬g < 1 := by omega
  by_cases h1 : Nat.log2 g = 0
  · rw [if_pos h1]
    simp only [h0', if_false, h1]
    rfl
  rw [if_neg h1]
  have hb1 : (g.log2 == 0) = false := by simp [h1]
  by_cases h2 : branch.length ≠ Nat.log2 g
  · rw [if_pos h2]
    simp only [h0', if_false, h1]
    have hb2 : (branch.length != g.log2) = true := by simp [h2]
    simp only [bind, Except.bind, hb1, hb2, Bool.false_eq_true, if_false, if_true]
    rfl
  · rw [if_neg h2]
    simp only [h0', if_false, h1]
    have hb2 : (branch.length != g.log2) = false := by simp at h2; simp [h2]
    simp only [bind, Except.bind, hb1, hb2, Bool.false_eq_true, if_false, if_true, checkChunk_ok leaf hleaf,
      checkChunks_ok branch hbranch]
    simp only [pure, Except.pure, Ssz.Reference.withCodes, Except.map, beq_bytes, climb_all]
    by_cases h : climbN g leaf branch branch.length = root <;> simp [h]

end Ssz.ARM64.ssz_verify_merkle_proof
