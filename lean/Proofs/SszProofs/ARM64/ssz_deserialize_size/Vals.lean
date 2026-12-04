import SszProofs.ARM64.ssz_deserialize_size.SetupB
import SszProofs.ARM64.ssz_subtree_root.ZeroPath
import SszProofs.Reference.DecodeWalkLink

/-!
`ssz_deserialize_size`: the values the head and the setup load, against the contract
memory: the descriptor fields, the root `TypeNode` address and fields, `scratch.size`
and the serialized ByteList header.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The layout facts of a valid descriptor that the code uses. -/
theorem dfacts (he : entry m a) :
    48 ≤ (descriptorAt m a.type).nodesOffset ∧ a.type + (descriptorAt m a.type).size ≤ 2 ^ 64 ∧
      (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount ∧
      (descriptorAt m a.type).nodesOffset + 72 * (descriptorAt m a.type).nodesCount ≤
        (descriptorAt m a.type).fieldsOffset ∧
      (descriptorAt m a.type).fieldsOffset ≤ (descriptorAt m a.type).size := by
  obtain ⟨hv, _⟩ := he
  obtain ⟨_, hfit, h48, _, hn, _, hf, hr, _⟩ := hv
  unfold Fits at hfit
  unfold descFixed at h48
  unfold nodeStride at hn
  exact ⟨h48, hfit, hr, hn, by omega⟩

/-- The descriptor ends below 2^64 (the entry's last conjunct). -/
theorem desc_end (he : entry m a) : a.type + (descriptorAt m a.type).size < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := he
  exact h

theorem desc_rd {k : Nat} (hk : k + 8 ≤ (descriptorAt m a.type).size) :
    ∀ p, Ssz.Layout.Within (a.type + k) 8 p → readable m a p := by
  intro p hp
  left
  unfold descriptorBytes Ssz.Layout.Within at *
  omega

theorem desc_fit (he : entry m a) {k : Nat} (hk : k + 8 ≤ (descriptorAt m a.type).size) : a.type + k + 8 ≤ 2 ^ 64 := by
  have := (dfacts he).2.1; omega

theorem ofNat_add64 (x : Nat) (k : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) :=
  (BitVec.ofNat_add x k).symm

theorem rT_add (A : Adm e m a) (k : Nat) :
    rT e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.type + k) := by
  rw [reg0 A, ofNat_add64]

/-- A descriptor word after ENTER. -/
theorem desc_val (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ (descriptorAt m a.type).size) :
    (m0 e.state).read64 (rT e.state + BitVec.ofNat 64 k) = BitVec.ofNat 64 (u64At m (a.type + k)) := by
  rw [rT_add A]
  exact rd0 A (desc_fit he hk) (fun p hp => Or.inl (desc_rd hk p hp))

theorem nOff_val (he : entry m a) (A : Adm e m a) :
    nOff e.state = BitVec.ofNat 64 (descriptorAt m a.type).nodesOffset := by
  have := dfacts he
  exact desc_val he A (k := 8) (by omega)

theorem fOff_val (he : entry m a) (A : Adm e m a) :
    fOff e.state = BitVec.ofNat 64 (descriptorAt m a.type).fieldsOffset := by
  have := dfacts he
  exact desc_val he A (k := 24) (by omega)

theorem rootI_val (he : entry m a) (A : Adm e m a) : rootI e.state = BitVec.ofNat 64 (descriptorAt m a.type).root := by
  have := dfacts he
  exact desc_val he A (k := 40) (by omega)

/-- The root node's address. -/
abbrev nodeN (m : Bytes) (a : Args) : Nat := (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root

theorem node_in (he : entry m a) :
    a.type + 48 ≤ nodeN m a ∧ nodeN m a + 72 ≤ a.type + (descriptorAt m a.type).size := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dfacts he
  have : 72 * (descriptorAt m a.type).root + 72 ≤ 72 * (descriptorAt m a.type).nodesCount := by omega
  unfold nodeN Descriptor.nodeAddr nodeStride
  have hb : (descriptorAt m a.type).base = a.type := rfl
  rw [hb]; omega

theorem nodeA_val (he : entry m a) (A : Adm e m a) : nodeA e.state = BitVec.ofNat 64 (nodeN m a) := by
  rw [nodeA, nOff_val he A, rootI_val he A, reg0 A]
  have e72 : (0x0048#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 72 := rfl
  rw [e72, ofNat_add64, ← BitVec.ofNat_mul, ofNat_add64]
  unfold nodeN Descriptor.nodeAddr nodeStride
  have hb : (descriptorAt m a.type).base = a.type := rfl
  rw [hb, Nat.mul_comm (descriptorAt m a.type).root 72]

theorem rootNode_eq (he : entry m a) : rootNode m a.type = nodeAt m (nodeN m a) := by
  unfold rootNode Descriptor.node?
  rw [if_pos (dfacts he).2.2.1]
  rfl

theorem node_rd (he : entry m a) {k : Nat} (hk : k + 8 ≤ 72) :
    ∀ p, Ssz.Layout.Within (nodeN m a + k) 8 p → readable m a p := by
  have hn := node_in he
  intro p hp
  left
  unfold descriptorBytes Ssz.Layout.Within at *; unfold nodeN at hn hp; omega

/-- A word of the root node after ENTER. -/
theorem node_val (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 72) :
    (m0 e.state).read64 (nodeA e.state + BitVec.ofNat 64 k) = BitVec.ofNat 64 (u64At m (nodeN m a + k)) := by
  have hn := node_in he
  have hf := (dfacts he).2.1
  rw [nodeA_val he A, ofNat_add64]
  exact rd0 A (by omega) (fun p hp => Or.inl (node_rd he hk p hp))

theorem needW_val (he : entry m a) (A : Adm e m a) :
    needW e.state = BitVec.ofNat 64 (rootNode m a.type).scratch := by
  rw [rootNode_eq he]; exact node_val he A (k := 64) (by omega)

theorem szz_val (he : entry m a) (A : Adm e m a) :
    szz e.state = BitVec.ofNat 64 (rootNode m a.type).sszSize := by
  rw [rootNode_eq he]; exact node_val he A (k := 24) (by omega)

theorem kindW_val (he : entry m a) (A : Adm e m a) :
    kindW e.state = BitVec.ofNat 64 (rootNode m a.type).kind := by
  rw [rootNode_eq he, kindW, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, node_val he A (k := 0) (by omega),
    Nat.add_zero]
  rfl

theorem memSize_val (he : entry m a) (A : Adm e m a) :
    (m0 e.state).read64 (nodeA e.state + 32#64) = BitVec.ofNat 64 (rootNode m a.type).memSize := by
  rw [rootNode_eq he]; exact node_val he A (k := 32) (by omega)

theorem scr_fit (he : entry m a) : a.scratch + scratchSize m a.scratch ≤ 2 ^ 64 ∧ 8 ≤ scratchSize m a.scratch ∧
    a.scratch % 8 = 0 := by
  obtain ⟨_, _, ⟨h8, hs, hf⟩, _⟩ := he
  unfold Fits at hf
  exact ⟨hf, hs, h8⟩

theorem szW_val (he : entry m a) (A : Adm e m a) : szW e.state = BitVec.ofNat 64 (scratchSize m a.scratch) := by
  have := scr_fit he
  rw [szW, reg2 A, BitVec.add_zero]
  exact rd0 A (by omega) (fun p hp => Or.inl (Or.inr (Or.inr (Or.inr hp))))

/-- The size check: the branch to BUFFER_TOO_SMALL is taken exactly when `scratch` is
below the root node's `scratch` bytes. -/
theorem cc_iff (he : entry m a) (A : Adm e m a) :
    ConditionHolds .CC (Ssz.ARM64.ssz_verify_merkle_proof.subFlags (szW e.state) (needW e.state)) =
      decide (scratchSize m a.scratch < (rootNode m a.type).scratch) := by
  rw [szW_val he A, needW_val he A]
  have l1 : scratchSize m a.scratch < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have l2 : (rootNode m a.type).scratch < 2 ^ 64 := by
    rw [rootNode_eq he]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  exact Ssz.ARM64.ssz_subtree_root.cc_ofNat l1 l2

/-- The serialized ByteList header facts. -/
theorem bl_facts (he : entry m a) :
    a.serialized + 24 ≤ 2 ^ 64 ∧
      a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized < 2 ^ 64 ∧
      byteListCount m a.serialized < 2 ^ 32 ∧
      a.serialized + byteListOffset m a.serialized + byteListCount m a.serialized ≤ 2 ^ 63 := by
  obtain ⟨_, ⟨_, h24, _, hle, hf⟩, _, _, _, _, _, _, _, _, h1, h2, h3, _⟩ := he
  unfold Fits at hf
  exact ⟨by omega, h1, h2, h3⟩

theorem bl_rd {k : Nat} (hk : k + 8 ≤ 24) : ∀ p, Ssz.Layout.Within (a.serialized + k) 8 p → readable m a p := by
  intro p hp
  right; left
  unfold Ssz.Layout.Within at *; omega

theorem sOff_val (he : entry m a) (A : Adm e m a) :
    sOff e.state = BitVec.ofNat 64 (byteListOffset m a.serialized) := by
  have := (bl_facts he).1
  rw [sOff, reg1 A, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]
  exact rd0 A (by omega) (fun p hp => Or.inl (bl_rd (k := 8) (by omega) p hp))

theorem cnt_val (he : entry m a) (A : Adm e m a) :
    cnt e.state = BitVec.ofNat 64 (byteListCount m a.serialized) := by
  have := (bl_facts he).1
  rw [cnt, reg1 A, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add64]
  exact rd0 A (by omega) (fun p hp => Or.inl (bl_rd (k := 16) (by omega) p hp))

/-- The start of the encoding. -/
abbrev startN (m : Bytes) (a : Args) : Nat := a.serialized + byteListOffset m a.serialized

theorem stA_val (he : entry m a) (A : Adm e m a) : stA e.state = BitVec.ofNat 64 (startN m a) := by
  rw [stA, reg1 A, sOff_val he A, ofNat_add64]

theorem end_val (he : entry m a) (A : Adm e m a) :
    stA e.state + cnt e.state = BitVec.ofNat 64 (startN m a + byteListCount m a.serialized) := by
  rw [stA_val he A, cnt_val he A, ofNat_add64]

end

end Ssz.ARM64.ssz_deserialize_size
