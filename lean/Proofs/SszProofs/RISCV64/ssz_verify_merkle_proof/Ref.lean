import SszReference.Contract.ssz_verify_merkle_proof
import SszProofs.Reference.VerifyWalk

/-! The reference of `ssz_verify_merkle_proof` in the form the machine proof uses:
the four outcomes by the generalized index and the branch count, and the climb
as a fold over the branch, one level per loop iteration. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open EthLib.Serialization.Ssz
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (rootAt bytesAt gindexAt branchNodes branchCount branchOffset)

abbrev Bytes' := Crypto.Baseline.Memory

/-- One level of the climb: bit `j` of `g` clear puts the node on the left. -/
def hashStep (g j : Nat) (node sib : ByteArray) : ByteArray :=
  if (g >>> j) % 2 = 0 then EthLib.Cryptography.Hash.Sha256.hash (node ++ sib)
  else EthLib.Cryptography.Hash.Sha256.hash (sib ++ node)

/-- The climb from level `j`, one branch node per level. -/
def climbFrom (g : Nat) : Nat → ByteArray → List ByteArray → ByteArray
  | _, node, [] => node
  | j, node, b :: r => climbFrom g (j + 1) (hashStep g j node b) r

theorem climb_eq (g : Nat) : ∀ (br : List ByteArray) (l : Nat) (node : ByteArray),
    (EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => combineM EthLib.Cryptography.Hash.Sha256.hash)
      ⟨l, g >>> l⟩ node br).run = climbFrom g l node br
  | [], _, _ => rfl
  | b :: r, l, node => by
    have ih := climb_eq g r (l + 1)
    have hp : (EthLib.Cryptography.Merkle.Position.parent ⟨l, g >>> l⟩) = ⟨l + 1, g >>> (l + 1)⟩ := by
      simp only [EthLib.Cryptography.Merkle.Position.parent, Nat.shiftRight_succ]
    simp only [EthLib.Cryptography.Merkle.climb, hp]
    rw [climbFrom, ← ih]
    congr 1
    simp only [EthLib.Cryptography.Merkle.ordered, EthLib.Cryptography.Merkle.Position.isLeft, hashStep,
      combineM]
    by_cases h : g >>> l % 2 = 0 <;> simp [h] <;> rfl

theorem climbFrom_snoc (g : Nat) : ∀ (xs : List ByteArray) (l : Nat) (node b : ByteArray),
    climbFrom g l node (xs ++ [b]) = hashStep g (l + xs.length) (climbFrom g l node xs) b
  | [], l, node, b => rfl
  | x :: xs, l, node, b => by
    simp only [List.cons_append, climbFrom, List.length_cons]
    rw [climbFrom_snoc g xs (l + 1)]
    congr 1; omega

/-- The node after `i` levels of the climb from the leaf at entry. -/
def nodeVal (m : Bytes') (a : Args) (i : Nat) : ByteArray :=
  climbFrom (gindexAt m a.gindex) 0 (rootAt m a.leaf)
    ((List.range i).map fun k => rootAt m (a.branch + branchOffset m a.branch + 32 * k))

theorem nodeVal_zero (m : Bytes') (a : Args) : nodeVal m a 0 = rootAt m a.leaf := rfl

theorem nodeVal_succ (m : Bytes') (a : Args) (i : Nat) :
    nodeVal m a (i + 1) = hashStep (gindexAt m a.gindex) i (nodeVal m a i)
      (rootAt m (a.branch + branchOffset m a.branch + 32 * i)) := by
  unfold nodeVal
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, climbFrom_snoc]
  simp

theorem branchNodes_eq (m : Bytes') (a : Args) :
    branchNodes m a.branch =
      (List.range (branchCount m a.branch)).map fun k => rootAt m (a.branch + branchOffset m a.branch + 32 * k) :=
  rfl

theorem beq_iff (x y : ByteArray) : (x == y) = decide (x = y) := by
  cases x with
  | mk a => cases y with
    | mk b =>
      rw [show (ByteArray.mk a == ByteArray.mk b) = (a == b) from rfl]
      by_cases h : a = b
      · subst h; simp
      · simp [h]

theorem checkChunk_of (x : ByteArray) (h : x.data.size = 32) : checkChunk x = .ok () := by
  simp only [checkChunk, toChunk, EthLib.Base.exactBytes, EthLib.Base.exactArray, EthLib.Base.exactArray?,
    bytesPerChunk, h]
  rfl

theorem checkChunks_of : ∀ l : List ByteArray, (∀ x ∈ l, x.data.size = 32) → checkChunks l = .ok ()
  | [], _ => rfl
  | x :: r, h => by
    simp only [checkChunks, checkChunk_of x (h x (by simp)), checkChunks_of r (fun y hy => h y (by simp [hy]))]
    rfl

theorem rootAt_size (m : Bytes') (x : Nat) : (rootAt m x).data.size = 32 := by simp [rootAt, bytesAt]

/-! ## The four outcomes -/

section
variable {m : Bytes'} {a : Args}

/-! ## The loop-level reference (`Ssz.Reference.verifyWalk`)

The outcomes below go through `VerifyWalk.verifyWalk_eq`: the contract's reference is the
loop-level walk, and one machine loop turn is one `verifyStep`. -/

theorem hashStep_eq (g j : Nat) (node sib : ByteArray) :
    hashStep g j node sib = Ssz.Reference.verifyStep g j node sib := by
  unfold hashStep Ssz.Reference.verifyStep Ssz.Reference.hashPair
  have key : g.testBit j = decide ((g >>> j) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : (g >>> j) % 2 = 0
  · simp [h, key]
  · have h1 : (g >>> j) % 2 = 1 := by omega
    simp [h, h1, key]

theorem climbFrom_eq (g : Nat) : ∀ (br : List ByteArray) (l : Nat) (node : ByteArray),
    climbFrom g l node br = Ssz.Reference.verifyClimb g l node br
  | [], _, _ => rfl
  | b :: r, l, node => by
    simp only [climbFrom, Ssz.Reference.verifyClimb, hashStep_eq]
    exact climbFrom_eq g r (l + 1) _

theorem ref_walk (m : Bytes') (a : Args) :
    reference m a = Ssz.Reference.verifyWalk (rootAt m a.leaf) (branchNodes m a.branch) (gindexAt m a.gindex)
      (rootAt m a.root) := by
  unfold reference
  rw [Ssz.Proofs.Reference.VerifyWalk.verifyWalk_eq _ _ _ _
    (Ssz.Proofs.Reference.VerifyWalk.rootAt_size m a.leaf)
    (Ssz.Proofs.Reference.VerifyWalk.branchNodes_size m a.branch)]

theorem ref_zero (h : gindexAt m a.gindex = 0) : reference m a = .error Ssz.Status.NOT_A_GINDEX := by
  rw [ref_walk]; unfold Ssz.Reference.verifyWalk; simp [h]

theorem ref_one (h : gindexAt m a.gindex = 1) : reference m a = .error Ssz.Status.ROOT_HAS_NO_BRANCH := by
  rw [ref_walk]; unfold Ssz.Reference.verifyWalk; simp [h, show Nat.log2 1 = 0 from rfl]

theorem log2_pos {g : Nat} (h2 : 2 ≤ g) : 1 ≤ Nat.log2 g :=
  (Nat.le_log2 (by omega)).mpr (by simpa using h2)

theorem ref_len (h2 : 2 ≤ gindexAt m a.gindex) (hn : branchCount m a.branch ≠ Nat.log2 (gindexAt m a.gindex)) :
    reference m a = .error Ssz.Status.BRANCH_LENGTH := by
  have l1 := log2_pos h2
  rw [ref_walk]; unfold Ssz.Reference.verifyWalk
  rw [if_neg (by omega), if_neg (by omega), if_pos (by rw [branchNodes_eq, List.length_map, List.length_range]; exact hn)]

theorem ref_ok (h2 : 2 ≤ gindexAt m a.gindex) (hn : branchCount m a.branch = Nat.log2 (gindexAt m a.gindex)) :
    reference m a = .ok (if nodeVal m a (branchCount m a.branch) = rootAt m a.root then 1 else 0) := by
  have l1 := log2_pos h2
  rw [ref_walk]; unfold Ssz.Reference.verifyWalk
  rw [if_neg (by omega), if_neg (by omega),
    if_neg (by rw [branchNodes_eq, List.length_map, List.length_range]; exact fun h => h hn)]
  unfold nodeVal
  rw [climbFrom_eq, branchNodes_eq]

end

end Ssz.RISCV64.ssz_verify_merkle_proof
