import SszProofs.RISCV64.ssz_build_proof.Main
import SszProofs.RISCV64.ssz_hash_tree_root.Witness

/-! Non-vacuity of the RISC-V `ssz_build_proof` contract: one concrete entry meets the contract
entry and the admissible entry of the machine of `ssz_build_proof.equal`.

The memory of `ssz_hash_tree_root.Witness` (`MerkleWitness.mW`): the descriptor of a container
with one `Boolean` field at B (224 bytes), the value at B + 0x400, the scratch at B + 0x800 (its
size word is 512). Here the `GeneralizedIndex` is the word at B + 0x600 and the branch is the
buffer at B + 0x300, whose size word is 88 (the word the `sha` header of that memory holds). -/

namespace Ssz.RISCV64.ssz_build_proof.Witness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.Contract.BuildProof
open Ssz.Reference
open Ssz.RISCV64.MerkleWitness (B desc mW dataF env_mem dvalid size_eq admissibleBig)
open Ssz.RISCV64.Example (dataLo dataHi env)
open Ssz.RISCV64.ssz_hash_tree_root.Witness (value scratch top_some extent_eq ss_eq value_range inputs)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def gindex : Nat := B + 0x600
def branch : Nat := B + 0x300

def a0 : Args := ⟨desc, value, gindex, scratch, branch⟩

def e0 : Machine.Env := env Image.ssz_build_proof (args a0) dataF

theorem bs_eq : branchSize mW branch = 88 := by decide +kernel

theorem entryW : entry mW a0 := by
  show TypedValue mW desc value ∧ GindexBuffer gindex ∧ ScratchBuffer mW scratch ∧ BranchOutput mW branch ∧
    Apart branch (branchSize mW branch) scratch (scratchSize mW scratch) ∧
    ApartFromInputs mW desc value branch (branchSize mW branch) ∧
    ApartFromInputs mW desc value scratch (scratchSize mW scratch) ∧
    Apart branch (branchSize mW branch) gindex 8 ∧ Apart scratch (scratchSize mW scratch) gindex 8 ∧
    scratch + scratchSize mW scratch < 2 ^ 64 ∧ desc + (descriptorAt mW desc).size < 2 ^ 64
  refine ⟨⟨dvalid, (readTop (descriptorAt mW desc) mW (descriptorAt mW desc).root value).get top_some,
      by unfold value B; decide, by rw [extent_eq]; unfold value B; decide, by simp⟩,
    ⟨by unfold gindex B; decide, by unfold Fits gindex B; decide⟩,
    ⟨by unfold scratch B; decide, by rw [ss_eq]; decide, by unfold Fits; rw [ss_eq]; unfold scratch B; decide⟩,
    ⟨by unfold branch B; decide, by rw [bs_eq]; decide, by unfold Fits; rw [bs_eq]; unfold branch B; decide⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, by rw [size_eq]; unfold desc B; decide⟩
  · rw [bs_eq, ss_eq]; unfold Apart branch scratch B; decide
  · rw [bs_eq]; exact inputs _ _ (by unfold branch value desc B; omega)
  · rw [ss_eq]; exact inputs _ _ (by unfold scratch value desc B; omega)
  · rw [bs_eq]; unfold Apart branch gindex B; decide
  · rw [ss_eq]; unfold Apart scratch gindex B; decide
  · rw [ss_eq]; unfold scratch B; decide

theorem data_range (p : Crypto.Baseline.Address) (hp : readable mW a0 p ∨ writable mW a0 p) :
    B ≤ p.toNat ∧ p.toNat < B + 0x1000 := by
  rcases hp with r | w
  · rcases r with d | v | g | s | b
    · have h : Within desc (descriptorAt mW desc).size p := d
      rw [size_eq] at h; unfold Within desc at h; omega
    · have := value_range p v; unfold value at this; omega
    · simp only [Within, a0, gindex] at g; omega
    · simp only [Within, a0, scratch] at s; omega
    · simp only [Within, a0, branch] at b; omega
  · rcases w with b | s
    · have h : Within branch (branchSize mW branch) p := b
      rw [bs_eq] at h; unfold Within branch at h; omega
    · have h : Within scratch (scratchSize mW scratch) p := s
      rw [ss_eq] at h; unfold Within scratch at h; omega

theorem adm0 : machine.admissible e0 mW a0 := by
  show MachineL.Admissible _ _ _ _ _ e0 mW
  rw [← env_mem Image.ssz_build_proof (args a0)]
  apply admissibleBig _ _ _ (by unfold bound; decide) (by decide)
  · intro x hx; simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : readable mW a0 p ∨ writable mW a0 p := by
      rw [← env_mem Image.ssz_build_proof (args a0)]; exact hp
    have := data_range p hp'
    unfold dataLo dataHi; unfold B at this
    omega

/-- The contract entry and the admissible entry of the RISC-V machine of
`ssz_build_proof.equal` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, mW, a0, entryW, adm0⟩

end Ssz.RISCV64.ssz_build_proof.Witness
