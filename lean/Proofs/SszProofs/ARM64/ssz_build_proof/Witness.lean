import SszProofs.ARM64.ssz_build_proof.Equal
import SszProofs.ARM64.ssz_hash_tree_root.Witness

/-!
Non-vacuity of the ARM64 `ssz_build_proof` contract instance (`ssz_build_proof.equal`): one
concrete entry meets the contract's entry conditions and the admissible assumptions of
`machineA` (memory: `MerkleWitness`).

Placement of `MerkleWitness` and `ssz_hash_tree_root.Witness`: the text at 0x100000 (a
multiple of 8), the descriptor of a container with one `Boolean` field at 0x200000
(224 bytes), the value at 0x200400 (1 byte), the scratch at 0x200800 with size word 512.
Here the `GeneralizedIndex` is the word 3 at 0x200500 (index 3, one node), the branch the
buffer at 0x200300 with size word 88, SP = 0x300000 with the 4880-byte stack region.
-/

namespace Ssz.ARM64.ssz_build_proof.Witness

open Arm64 Ssz.ARM64.Contract Crypto.ARM64.Imported
open Ssz.Contract.BuildProof Ssz.Contract.L2 Ssz.Layout
open Ssz.ARM64.MerkleWitness (desc work m envOf stOf adm_gen dvalid size_eq)
open Ssz.ARM64.ssz_hash_tree_root.Witness (value typed value_span ss_eq)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def gindex : Nat := 0x200500
def branch : Nat := 0x200300

def a0 : Args := ⟨desc, value, gindex, work, branch⟩

def e0 : Env := envOf 2496 desc value gindex work branch 4880

theorem bs_eq : branchSize m branch = 88 := by decide +kernel

theorem index_eq : index m a0 = 3 := by decide +kernel

theorem entryW : spec.entry m a0 := by
  refine ⟨typed, by show gindex % 8 = 0 ∧ Fits gindex 8; unfold Fits gindex; decide, ?_, ?_, ?_, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show work % 8 = 0 ∧ 8 ≤ scratchSize m work ∧ Fits work (scratchSize m work)
    rw [ss_eq]; unfold Fits work; decide
  · show branch % 8 = 0 ∧ 24 ≤ branchSize m branch ∧ Fits branch (branchSize m branch)
    rw [bs_eq]; unfold Fits branch; decide
  · show Ssz.Layout.Apart branch (branchSize m branch) work (scratchSize m work)
    rw [bs_eq, ss_eq]; unfold Ssz.Layout.Apart branch work; decide
  · show Ssz.Layout.Apart branch (branchSize m branch) desc (descriptorAt m desc).size
    rw [bs_eq, size_eq]; unfold Ssz.Layout.Apart branch desc; decide
  · intro p hp w
    have := value_span p hp
    have w' : Ssz.Layout.Within branch (branchSize m branch) p := w
    rw [bs_eq] at w'
    simp only [Ssz.Layout.Within, branch] at w'
    omega
  · show Ssz.Layout.Apart work (scratchSize m work) desc (descriptorAt m desc).size
    rw [ss_eq, size_eq]; unfold Ssz.Layout.Apart work desc; decide
  · intro p hp w
    have := value_span p hp
    have w' : Ssz.Layout.Within work (scratchSize m work) p := w
    rw [ss_eq] at w'
    simp only [Ssz.Layout.Within, work] at w'
    omega
  · show Ssz.Layout.Apart branch (branchSize m branch) gindex 8
    rw [bs_eq]; unfold Ssz.Layout.Apart branch gindex; decide
  · show Ssz.Layout.Apart work (scratchSize m work) gindex 8
    rw [ss_eq]; unfold Ssz.Layout.Apart work gindex; decide
  · show work + scratchSize m work < 2 ^ 64
    rw [ss_eq]; unfold work; decide
  · show desc + (descriptorAt m desc).size < 2 ^ 64
    rw [size_eq]; unfold desc; decide

theorem data_range (p : Address) (hp : readable m a0 p ∨ writable m a0 p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  rcases hp with r | w
  · rcases r with d | v | g | s | b
    · have : Ssz.Layout.Within desc (descriptorAt m desc).size p := d
      rw [size_eq] at this
      simp only [Ssz.Layout.Within, desc] at this
      omega
    · have := value_span p v; omega
    · simp only [Ssz.Layout.Within, a0, gindex] at g; omega
    · simp only [Ssz.Layout.Within, a0, work] at s; omega
    · simp only [Ssz.Layout.Within, a0, branch] at b; omega
  · rcases w with b | s
    · have : Ssz.Layout.Within branch (branchSize m branch) p := b
      rw [bs_eq] at this
      simp only [Ssz.Layout.Within, branch] at this
      omega
    · have : Ssz.Layout.Within work (scratchSize m work) p := s
      rw [ss_eq] at this
      simp only [Ssz.Layout.Within, work] at this
      omega

theorem admW : machineA.admissible e0 m a0 := by
  refine ⟨?_, by decide⟩
  show Admissible 2496 (argList a0) 4880 (readable m a0) (writable m a0) e0 m
  refine adm_gen 2496 desc value gindex work branch 4880 _ _ _ (by decide) rfl ?_ ?_ (fun p hp => data_range p hp)
  · intro i hi
    simp only [argList, a0, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  · intro v hv
    simp only [argList, a0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of `machineA`, the ARM64 machine of `ssz_build_proof` with an 8 byte aligned
load address. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machineA.admissible e m a :=
  ⟨e0, m, a0, entryW, admW⟩

end Ssz.ARM64.ssz_build_proof.Witness
