import SszProofs.Reference.LevelWalk
import SszProofs.Reference.BuildProofWalkTree
import SszReference.Contract.ssz_build_proof

/-!
No-wrap facts for the loop-level references: each sum, shift and product that the
assembly computes in a 64-bit register, with the bound that keeps it below 2^64 on
the contract entry. The walks use natural numbers; these lemmas let an ISA proof
read each register value as the walk's number.

- `Level` fields read from memory are below 2^64 (`levelAt_lt`), and so is every node
  field (`node_chunks_lt`).
- `ssz_value_level`: the depth `64 − clz(chunks − 1)` is `bitLength`, at most 64, and
  it is characterised by `bitLength_spec` (`levelDepth_le`).
- `ssz_subtree_root`: leaf numbers `lo + k` stay below `count` (`subtree_index_lt`),
  the leaf count is below 2^64 (`subtreeLeaves_lt`), the shift `1 << depth` is taken
  only for `depth < 64`, the merge loop's bit number stays below 64 (`merge_j_lt`), and
  the work area offsets end at `work + size` ≤ 2^64 (`subtree_work_fits`).
- `ssz_level_leaf`: `32 × index` is below `b` (`packed_index_lt`), and the copy stays
  inside `[32 × index, b)` (`packed_copy_le`).
- `ssz_build_proof`: `D = 63 − clz(index)` is below 64 (`gindex_bits_lt`), the sibling
  range `(q xor 1) << (depth − step)` is below 2^depth (`sib_lo_lt`), with `q` below
  2^step (`q_step_lt`), and every branch node lies inside a branch that passed the size
  check (`branch_slot_fits`).

The sums that need the slot's read and `SlotFits` are in MerkleWalkBounds2.lean:
`ValueLevel.packed_nowrap`, `LevelLeaf.copy_nowrap`, `ChildLevel.child_nowrap`.
-/
namespace Ssz.Proofs.Reference.MerkleWalkBounds

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := MerklePacked.readLE_lt m 8 a

/-- Every field of a `Level` read from memory is below 2^64. -/
theorem levelAt_lt (m : Memory) (l : Nat) :
    let L := levelAt m l
    L.mode < 2 ^ 64 ∧ L.count < 2 ^ 64 ∧ L.a < 2 ^ 64 ∧ L.b < 2 ^ 64 ∧ L.c < 2 ^ 64 ∧ L.depth < 2 ^ 64 ∧
      L.mixin < 2 ^ 64 ∧ L.length < 2 ^ 64 ∧ L.walkI < 2 ^ 64 ∧ L.walkV < 2 ^ 64 :=
  ⟨u64At_lt _ _, u64At_lt _ _, u64At_lt _ _, u64At_lt _ _, u64At_lt _ _, u64At_lt _ _, u64At_lt _ _,
    u64At_lt _ _, u64At_lt _ _, u64At_lt _ _⟩

theorem node_chunks_lt (D : Descriptor) (i : Nat) : ((D.node? i).getD default).chunks < 2 ^ 64 := by
  unfold Descriptor.node?
  split
  · exact u64At_lt _ _
  · exact Nat.two_pow_pos 64

/-! ## `ssz_value_level`: the depth -/

/-- `bitLength x` is the `64 − clz(x)` of a u64: `x < 2^bitLength` and, for `x ≠ 0`,
`2^(bitLength − 1) ≤ x`. -/
theorem bitLength_spec (x : Nat) :
    x < 2 ^ bitLength x ∧ (x ≠ 0 → 2 ^ (bitLength x - 1) ≤ x) := by
  unfold bitLength
  by_cases h : x = 0
  · subst h; simp
  · rw [if_neg h]
    refine ⟨Nat.lt_log2_self, fun _ => ?_⟩
    rw [Nat.add_sub_cancel]
    exact Nat.log2_self_le h

theorem bitLength_le (x : Nat) (h : x < 2 ^ 64) : bitLength x ≤ 64 := by
  unfold bitLength
  split
  · omega
  · have := (Nat.log2_lt (by omega)).mpr h
    omega

/-- The depth `ssz_value_level` writes is at most 64. -/
theorem levelDepth_le (D : Descriptor) (i : Nat) : levelDepth ((D.node? i).getD default).chunks ≤ 64 :=
  bitLength_le _ (by have := node_chunks_lt D i; omega)

/-! ## `ssz_subtree_root` -/

theorem subtreeLeaves_le (count lo depth : Nat) : subtreeLeaves count lo depth ≤ count - lo := by
  unfold subtreeLeaves; split <;> omega

theorem subtreeLeaves_lt (count lo depth : Nat) (hc : count < 2 ^ 64) : subtreeLeaves count lo depth < 2 ^ 64 := by
  have := subtreeLeaves_le count lo depth; omega

/-- Leaf `lo + k` of the loop is below `count`, so below 2^64. -/
theorem subtree_index_lt (count lo depth k : Nat) (hk : k < subtreeLeaves count lo depth) : lo + k < count := by
  have := subtreeLeaves_le count lo depth; omega

/-- At each test of the merge loop the low `j` bits of `k` are 1 (`merge_spec`), so with
`k + 1 < 2^64` the bit number `j` is below 64 and the shift `k >> j` does not wrap. -/
theorem merge_j_lt (k j : Nat) (h : k % 2 ^ j = 2 ^ j - 1) (hk : k + 1 < 2 ^ 64) : j < 64 := by
  have h1 := Nat.mod_le k (2 ^ j)
  have h2 : 2 ^ j < 2 ^ 64 := by have := Nat.two_pow_pos j; omega
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp h2

/-- The leaf numbers `k` of the loop meet `k + 1 < 2^64` when `count < 2^64`. -/
theorem merge_k_lt (count lo depth k : Nat) (hc : count < 2 ^ 64) (hk : k < subtreeLeaves count lo depth) :
    k + 1 < 2 ^ 64 := by
  have := subtree_index_lt count lo depth k hk; omega

/-- The work area offsets of `ssz_subtree_root` end at `work + size`, below 2^64. -/
theorem subtree_work_fits (m : Memory) (a : Contract.SubtreeRoot.Args) (he : Contract.SubtreeRoot.spec.entry m a) :
    let dp := Contract.SubtreeRoot.depth m a
    subtreeNodeAt a.work dp + 32 ≤ 2 ^ 64 ∧
      subtreeLeafWorkAt a.work dp + subtreeLeafWorkSize (workSize m a.work) a.work dp ≤ 2 ^ 64 ∧
      ∀ j, j ≤ dp → subtreeSlotAt a.work j + 32 ≤ 2 ^ 64 := by
  dsimp only
  obtain ⟨h1, _, _, h4, h5, h6, _⟩ := SubtreeContract.SubtreeRoot.subtree_work m a he
  have hfit : a.work + workSize m a.work ≤ 2 ^ 64 := he.2.2.2.2.2.2.2.2.1.2.2
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  have := (h5 j hj).2
  omega

/-! ## `ssz_level_leaf`: packed leaves -/

theorem packed_index_lt (L : Level) (index : Nat) (h : index < (L.b + 31) / 32) : 32 * index < L.b := by
  omega

theorem packed_copy_le (L : Level) (index : Nat) (h : index < (L.b + 31) / 32) :
    packedCopyCount L index ≤ 32 ∧ 32 * index + packedCopyCount L index ≤ L.b := by
  unfold packedCopyCount; split <;> omega

/-! ## `ssz_build_proof` -/

/-- `D = 63 − clz(index)` is floor(log2 index), below 64 for a u64 index. -/
theorem gindex_bits_lt (index : Nat) (h0 : index ≠ 0) (h : index < 2 ^ 64) :
    Nat.log2 index < 64 ∧ 2 ^ Nat.log2 index ≤ index :=
  ⟨(Nat.log2_lt h0).mpr h, Nat.log2_self_le h0⟩

/-- `q` after `step` turns is below 2^step. -/
theorem q_step_lt (q s b : Nat) (hq : q < 2 ^ s) (hb : b < 2) : 2 * q + b < 2 ^ (s + 1) := by
  rw [Nat.pow_succ]; omega

/-- The sibling range of a turn, `(q' xor 1) << (depth − (step + 1))`, is below
2^depth, so below 2^64 for a depth of at most 64. -/
theorem sib_lo_lt (q s TD b : Nat) (hq : q < 2 ^ s) (hb : b < 2) (hs : s + 1 ≤ TD) :
    ((2 * q + b) ^^^ 1) <<< (TD - (s + 1)) < 2 ^ TD := by
  have hx : (2 * q + b) ^^^ 1 < 2 ^ (s + 1) := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · rw [Nat.add_zero, BuildProofWalk.xor_even, Nat.pow_succ]; omega
    · rw [BuildProofWalk.xor_odd, Nat.pow_succ]; omega
  rw [Nat.shiftLeft_eq]
  calc ((2 * q + b) ^^^ 1) * 2 ^ (TD - (s + 1)) < 2 ^ (s + 1) * 2 ^ (TD - (s + 1)) :=
        Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2 ^ TD := by rw [← Nat.pow_add]; congr 1; omega

/-- A branch that passed the size check holds node `k < D` at `branch + 24 + 32 k`,
inside `[branch, branch + size)` and below 2^64. -/
theorem branch_slot_fits (m : Memory) (a : Contract.BuildProof.Args) (he : Contract.BuildProof.spec.entry m a)
    (D k : Nat) (hD : 24 + 32 * D ≤ branchSize m a.branch) (hk : k < D) :
    a.branch + 24 + 32 * k + 32 ≤ a.branch + branchSize m a.branch ∧
      a.branch + branchSize m a.branch ≤ 2 ^ 64 := by
  have hfit : a.branch + branchSize m a.branch ≤ 2 ^ 64 := he.2.2.2.1.2.2
  exact ⟨by omega, hfit⟩

end Ssz.Proofs.Reference.MerkleWalkBounds
