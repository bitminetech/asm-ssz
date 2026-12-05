import SszProofs.ARM64.ssz_verify_merkle_proof.Entry

/-!
`entry_of`: the contract entry of `ssz_verify_merkle_proof` with `Admissible`
gives the machine entry `MEntry`.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (rootAt gindexAt branchNodes branchCount branchOffset branchSize u64At bytesAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem entry_of {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (he : entry m a) (adm : Adm e m a) :
    MEntry e.base e.sha e.state := by
  obtain ⟨⟨_, leafF⟩, ⟨_, rootF⟩, ⟨_, gF⟩, ⟨_, offLo, _, offFit, bF⟩, _, vF, -, -, -, -⟩ := he
  unfold Ssz.Layout.Fits at leafF rootF gF bF vF
  simp only [Ssz.Layout.branchOffset, Ssz.Layout.branchCount, Ssz.Layout.branchSize] at offLo offFit bF
  have r := room adm
  have rd : ∀ p, readable m a p → e.state.mem.canRead p 1 = true := adm.readPerm
  have wr : ∀ p, writable m a p → e.state.mem.canWrite p 1 = true := fun p h => (adm.writePerm p h).2
  have cntN := cnt_toNat adm
  simp only [Ssz.Layout.branchCount] at cntN
  have nodeN : ∀ k, k < (cntOf e.state).toNat → ∀ i, i < 32 →
      Ssz.Layout.Within (a.branch + branchOffset m a.branch) (32 * branchCount m a.branch)
        (BitVec.ofNat 64 (a.branch + branchOffset m a.branch + 32 * k) + BitVec.ofNat 64 i) := by
    intro k hk i hi
    rw [cntN] at hk
    simp only [Ssz.Layout.branchOffset, Ssz.Layout.branchCount]
    unfold Ssz.Layout.Within
    rw [toNat_offset (by
      have : 32 * k + 32 ≤ 32 * u64At m (a.branch + 16) := by omega
      omega)]
    constructor
    · omega
    · have : 32 * k + 32 ≤ 32 * u64At m (a.branch + 16) := by omega
      omega
  refine
    { frame := ⟨adm.spAligned, r, fun p h => adm.stackPerm p ((stack_iff adm p).mpr h), ?_, adm.placed.2.1⟩,
      linked := adm.linked, running := adm.running, pc := adm.pc,
      gRead := ?_, gOut := ?_, offRead := ?_, cntRead := ?_, hdrOut := ?_, leafRead := ?_, leafOut := ?_,
      rootRead := ?_, rootOut := ?_, nodesRead := ?_, nodesOut := ?_, validWrite := ?_, validOut := ?_ }
  · intro p hs hw
    have hi : image e p := Or.inr ((within_iff_nat adm.placed.2.1).mp hw)
    exact (adm.stackApart p ((stack_iff adm p).mpr hs)).1 hi
  · intro i hi
    rw [argG, reg2 adm, BitVec.add_zero]
    exact rd _ (Or.inr (Or.inl (within_offset_nat gF hi)))
  · intro p hp
    rw [argG, reg2 adm, BitVec.add_zero, within_nat_iff gF] at hp
    exact notStack_read adm (Or.inr (Or.inl hp))
  · intro i hi
    rw [argB, reg1 adm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_lit]
    exact rd _ (Or.inr (Or.inr (Or.inr (Or.inl (within_offset_nat (by omega) (by omega))))))
  · intro i hi
    rw [argB, reg1 adm, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_lit]
    exact rd _ (Or.inr (Or.inr (Or.inr (Or.inl (within_offset_nat (by omega) (by omega))))))
  · intro p hp
    rw [argB, reg1 adm, within_nat_iff (by omega)] at hp
    exact notStack_read adm (Or.inr (Or.inr (Or.inr (Or.inl hp))))
  · intro i hi
    rw [argL, reg0 adm]
    exact rd _ (Or.inl (within_offset_nat leafF hi))
  · intro p hp
    rw [argL, reg0 adm, within_nat_iff leafF] at hp
    exact notStack_read adm (Or.inl hp)
  · intro i hi
    rw [argR, reg3 adm]
    exact rd _ (Or.inr (Or.inr (Or.inl (within_offset_nat rootF hi))))
  · intro p hp
    rw [argR, reg3 adm, within_nat_iff rootF] at hp
    exact notStack_read adm (Or.inr (Or.inr (Or.inl hp)))
  · intro k hk i hi
    rw [node_eq adm]
    exact rd _ (Or.inr (Or.inr (Or.inr (Or.inr (nodeN k hk i hi)))))
  · intro k hk p hp
    have hk' := hk
    rw [cntN] at hk'
    have fits : a.branch + branchOffset m a.branch + 32 * k + 32 ≤ 2 ^ 64 := by
      simp only [Ssz.Layout.branchOffset]
      have : 32 * k + 32 ≤ 32 * u64At m (a.branch + 16) := by omega
      omega
    rw [node_eq adm, within_nat_iff fits] at hp
    apply notStack_read adm
    right; right; right; right
    unfold Ssz.Layout.Within at hp ⊢
    simp only [Ssz.Layout.branchOffset, Ssz.Layout.branchCount] at hp ⊢
    have : 32 * k + 32 ≤ 32 * u64At m (a.branch + 16) := by omega
    omega
  · rw [argV, reg4 adm, BitVec.add_zero, canWrite_bytes]
    intro i hi
    exact wr _ (within_offset_nat vF hi)
  · intro p hp
    rw [argV, reg4 adm, BitVec.add_zero, within_nat_iff vF] at hp
    exact notStack_write adm hp

end Ssz.ARM64.ssz_verify_merkle_proof
