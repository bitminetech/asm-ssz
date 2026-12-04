import SszProofs.RISCV64.ssz_hash_tree_root.Main
import SszProofs.RISCV64.ssz_level_root.Witness

/-! Non-vacuity of the RISC-V `ssz_hash_tree_root` contract: one concrete entry meets the
contract entry and the admissible entry of the machine of `ssz_hash_tree_root.equal`.

The memory of `ssz_level_root.Witness` (`MerkleWitness.mW`): the descriptor of a container with
one `Boolean` field at B, the value at B + 0x400; the scratch at B + 0x800 (its size word is 512)
and `root` at B + 0xa00. -/

namespace Ssz.RISCV64.ssz_hash_tree_root.Witness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.Contract.HashTreeRoot
open Ssz.Reference
open Ssz.RISCV64.MerkleWitness (B desc mW dataF env_mem dvalid size_eq admissibleBig)
open Ssz.RISCV64.Example (dataLo dataHi env)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def value : Nat := B + 0x400
def scratch : Nat := B + 0x800
def root : Nat := B + 0xa00

def a0 : Args := ⟨desc, value, scratch, root⟩

def e0 : Machine.Env := env Image.ssz_hash_tree_root (args a0) dataF

theorem top_some : (readTop (descriptorAt mW desc) mW (descriptorAt mW desc).root value).isSome = true := by
  decide +kernel

theorem extent_eq : topExtent (descriptorAt mW desc) mW (descriptorAt mW desc).root value = 1 := by
  decide +kernel

theorem ss_eq : scratchSize mW scratch = 512 := by decide +kernel

theorem value_range (p : Crypto.Baseline.Address) (hp : valueBytes mW desc value p) :
    value ≤ p.toNat ∧ p.toNat < value + 1 := by
  have h : Within value (topExtent (descriptorAt mW desc) mW (descriptorAt mW desc).root value) p := hp
  rw [extent_eq] at h
  exact h

theorem inputs (w n : Nat) (h : desc + 224 ≤ w ∧ (value + 1 ≤ w ∨ w + n ≤ value)) :
    ApartFromInputs mW desc value w n := by
  refine ⟨?_, fun p hp hw => ?_⟩
  · rw [size_eq]; unfold Apart; omega
  · have := value_range p hp
    unfold Within at hw
    omega

theorem entryW : entry mW a0 := by
  show TypedValue mW desc value ∧ ScratchBuffer mW scratch ∧ RootBuffer root ∧
    Apart root 32 scratch (scratchSize mW scratch) ∧ ApartFromInputs mW desc value root 32 ∧
    ApartFromInputs mW desc value scratch (scratchSize mW scratch) ∧ scratch + scratchSize mW scratch < 2 ^ 64 ∧
    desc + (descriptorAt mW desc).size < 2 ^ 64
  refine ⟨⟨dvalid, (readTop (descriptorAt mW desc) mW (descriptorAt mW desc).root value).get top_some,
      by unfold value B; decide, by rw [extent_eq]; unfold value B; decide, by simp⟩,
    ⟨by unfold scratch B; decide, by rw [ss_eq]; decide, by unfold Fits; rw [ss_eq]; unfold scratch B; decide⟩,
    by unfold RootBuffer Fits root B; decide, ?_, inputs root 32 (by unfold root value desc B; omega), ?_, ?_,
    by rw [size_eq]; unfold desc B; decide⟩
  · show Apart root 32 scratch (scratchSize mW scratch)
    rw [ss_eq]; unfold Apart root scratch B; decide
  · show ApartFromInputs mW desc value scratch (scratchSize mW scratch)
    rw [ss_eq]; exact inputs _ _ (by unfold scratch value desc B; omega)
  · show scratch + scratchSize mW scratch < 2 ^ 64
    rw [ss_eq]; unfold scratch B; decide

theorem data_range (p : Crypto.Baseline.Address) (hp : readable mW a0 p ∨ writable mW a0 p) :
    B ≤ p.toNat ∧ p.toNat < B + 0x1000 := by
  rcases hp with r | w
  · rcases r with d | v | s
    · have h : Within desc (descriptorAt mW desc).size p := d
      rw [size_eq] at h; unfold Within desc at h; omega
    · have := value_range p v; unfold value at this; omega
    · simp only [Within, a0, scratch] at s; omega
  · rcases w with r | s
    · simp only [Within, a0, root] at r; omega
    · have h : Within scratch (scratchSize mW scratch) p := s
      rw [ss_eq] at h; unfold Within scratch at h; omega

theorem adm0 : machine.admissible e0 mW a0 := by
  show MachineL.Admissible _ _ _ _ _ e0 mW
  rw [← env_mem Image.ssz_hash_tree_root (args a0)]
  apply admissibleBig _ _ _ (by unfold bound; decide) (by decide)
  · intro x hx; simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : readable mW a0 p ∨ writable mW a0 p := by
      rw [← env_mem Image.ssz_hash_tree_root (args a0)]; exact hp
    have := data_range p hp'
    unfold dataLo dataHi; unfold B at this
    omega

/-- The contract entry and the admissible entry of the RISC-V machine of
`ssz_hash_tree_root.equal` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, mW, a0, entryW, adm0⟩

end Ssz.RISCV64.ssz_hash_tree_root.Witness
