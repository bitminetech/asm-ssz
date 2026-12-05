import SszProofs.ARM64.ssz_serialize_size.Setup
import SszProofs.Reference.CallSiteEncodeTop2
import SszReference.Contract.L2
import SszProofs.ARM64.ssz_subtree_root.ZeroPath

/-!
`ssz_serialize_size` and `ssz_serialize`: the values the head and the setup load, against the contract
memory: the descriptor fields, the root `TypeNode` address and fields, and
`scratch.size`.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000

/-- The contract facts of both entries that the shared words use: `R` and `W` are the
caller's readable and writable bytes. -/
structure L2In (m : Bytes) (t v sc : Nat) (R W : Address → Prop) : Prop where
  tv : TypedValue m t v
  ve : v + valueExtent m t v ≤ 2 ^ 56
  sb : ScratchBuffer m sc
  inp : ApartFromInputs m t v sc (scratchSize m sc)
  dend : t + (descriptorAt m t).size < 2 ^ 64
  rD : ∀ p, descriptorBytes m t p → R p
  rV : ∀ p, valueBytes m t v p → R p
  rS : ∀ p, Ssz.Layout.Within sc 8 p → R p
  wS : ∀ p, scratchBytes m sc p → W p
  dW : ∀ p, descriptorBytes m t p → ¬W p
  vW : ∀ p, valueBytes m t v p → ¬W p

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

/-- The layout facts of a valid descriptor that the code uses. -/
theorem dfacts (L : L2In m t v sc R W) :
    48 ≤ (descriptorAt m t).nodesOffset ∧ t + (descriptorAt m t).size ≤ 2 ^ 64 ∧ (descriptorAt m t).root < (descriptorAt m t).nodesCount ∧
      (descriptorAt m t).nodesOffset + 72 * (descriptorAt m t).nodesCount ≤ (descriptorAt m t).fieldsOffset ∧
      (descriptorAt m t).fieldsOffset ≤ (descriptorAt m t).size := by
  obtain ⟨_, hfit, h48, _, hn, _, hf, hr, _⟩ := L.tv.1
  unfold Fits at hfit
  unfold descFixed at h48
  unfold nodeStride at hn
  exact ⟨h48, hfit, hr, hn, by omega⟩

theorem desc_rd (L : L2In m t v sc R W) {k : Nat} (hk : k + 8 ≤ (descriptorAt m t).size) :
    ∀ p, Ssz.Layout.Within (t + k) 8 p → R p := by
  intro p hp
  apply L.rD
  unfold descriptorBytes Ssz.Layout.Within at *
  omega

theorem desc_fit (L : L2In m t v sc R W) {k : Nat} (hk : k + 8 ≤ (descriptorAt m t).size) : t + k + 8 ≤ 2 ^ 64 := by
  have := (dfacts L).2.1; omega

theorem ofNat_add64 (x : Nat) (k : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) :=
  (BitVec.ofNat_add x k).symm

theorem rT_add (A : Adm o0 t v sc x3 R W e m) (k : Nat) :
    rT e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (t + k) := by
  rw [reg0 A, ofNat_add64]

/-- A descriptor word after ENTER. -/
theorem desc_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k + 8 ≤ (descriptorAt m t).size) :
    (m0 e.state).read64 (rT e.state + BitVec.ofNat 64 k) = BitVec.ofNat 64 (u64At m (t + k)) := by
  rw [rT_add A]
  exact rd0 A (desc_fit L hk) (fun p hp => Or.inl (desc_rd L hk p hp))

theorem nOff_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) : nOff e.state = BitVec.ofNat 64 (descriptorAt m t).nodesOffset := by
  have := dfacts L
  exact desc_val L A (k := 8) (by omega)

theorem fOff_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) : fOff e.state = BitVec.ofNat 64 (descriptorAt m t).fieldsOffset := by
  have := dfacts L
  exact desc_val L A (k := 24) (by omega)

theorem rootI_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) : rootI e.state = BitVec.ofNat 64 (descriptorAt m t).root := by
  have := dfacts L
  exact desc_val L A (k := 40) (by omega)

/-- The root node's address. -/
abbrev nodeN (m : Bytes) (t : Nat) : Nat := (descriptorAt m t).nodeAddr (descriptorAt m t).root

theorem node_in (L : L2In m t v sc R W) : t + 48 ≤ nodeN m t ∧ nodeN m t + 72 ≤ t + (descriptorAt m t).size := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dfacts L
  have : 72 * (descriptorAt m t).root + 72 ≤ 72 * (descriptorAt m t).nodesCount := by omega
  unfold nodeN Descriptor.nodeAddr nodeStride
  have hb : (descriptorAt m t).base = t := rfl
  rw [hb]; omega

theorem nodeA_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) : nodeA e.state = BitVec.ofNat 64 (nodeN m t) := by
  rw [nodeA, nOff_val L A, rootI_val L A, reg0 A]
  have e72 : (0x0048#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 72 := rfl
  rw [e72, ofNat_add64, ← BitVec.ofNat_mul, ofNat_add64]
  unfold nodeN Descriptor.nodeAddr nodeStride
  have hb : (descriptorAt m t).base = t := rfl
  rw [hb, Nat.mul_comm (descriptorAt m t).root 72]

theorem rootNode_eq (L : L2In m t v sc R W) : rootNode m t = nodeAt m (nodeN m t) := by
  unfold rootNode Descriptor.node?
  rw [if_pos (dfacts L).2.2.1]
  rfl

/-- A word of the root node after ENTER. -/
theorem node_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k + 8 ≤ 72) :
    (m0 e.state).read64 (nodeA e.state + BitVec.ofNat 64 k) = BitVec.ofNat 64 (u64At m (nodeN m t + k)) := by
  have hn := node_in L
  have hf := (dfacts L).2.1
  rw [nodeA_val L A, ofNat_add64]
  exact rd0 A (by omega) (fun p hp => Or.inl (L.rD p (by
    unfold descriptorBytes Ssz.Layout.Within at *; unfold nodeN at hn hp; omega)))

theorem needW_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) :
    needW e.state = BitVec.ofNat 64 (rootNode m t).scratch := by
  rw [rootNode_eq L]; exact node_val L A (k := 64) (by omega)

theorem szz_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) :
    szz e.state = BitVec.ofNat 64 (rootNode m t).sszSize := by
  rw [rootNode_eq L]; exact node_val L A (k := 24) (by omega)

theorem scr_fit (L : L2In m t v sc R W) : sc + scratchSize m sc ≤ 2 ^ 64 ∧ 8 ≤ scratchSize m sc ∧
    sc % 8 = 0 := by
  obtain ⟨h8, hs, hf⟩ := L.sb
  unfold Fits at hf
  exact ⟨hf, hs, h8⟩

theorem szW_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) : szW e.state = BitVec.ofNat 64 (scratchSize m sc) := by
  have := scr_fit L
  rw [szW, reg2 A, BitVec.add_zero]
  exact rd0 A (by omega) (fun p hp => Or.inl (L.rS p hp))

/-- The size check: the branch to BUFFER_TOO_SMALL is taken exactly when `scratch` is
below the root node's `scratch` bytes. -/
theorem cc_iff (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) :
    ConditionHolds .CC (Ssz.ARM64.ssz_verify_merkle_proof.subFlags (szW e.state) (needW e.state)) =
      decide (scratchSize m sc < (rootNode m t).scratch) := by
  rw [szW_val L A, needW_val L A]
  have l1 : scratchSize m sc < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have l2 : (rootNode m t).scratch < 2 ^ 64 := by
    rw [rootNode_eq L]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  exact Ssz.ARM64.ssz_subtree_root.cc_ofNat l1 l2

end

end Ssz.ARM64.ssz_serialize_size
