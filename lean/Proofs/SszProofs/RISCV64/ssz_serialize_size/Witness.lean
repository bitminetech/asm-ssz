import SszProofs.RISCV64.ssz_serialize_size.Main
import SszProofs.RISCV64.ssz_hash_tree_root.Witness

/-! Non-vacuity of the RISC-V `ssz_serialize_size` contract: one concrete entry meets the
contract entry and the admissible entry of the machine of `ssz_serialize_size.equal`.

The memory of `ssz_level_root.Witness` (`MerkleWitness.mW`): the descriptor of a container with
one `Boolean` field at B, the value at B + 0x400; the scratch at B + 0x800 (its size word is 512)
and `size` at B + 0xa00. -/

namespace Ssz.RISCV64.ssz_serialize_size.Witness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.Contract.SerializeSize
open Ssz.Reference
open Ssz.RISCV64.MerkleWitness (B desc mW dataF env_mem dvalid size_eq admissibleBig)
open Ssz.RISCV64.Example (dataLo dataHi env)
open Ssz.RISCV64.ssz_hash_tree_root.Witness (value scratch value_range inputs ss_eq)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def size : Nat := B + 0xa00

def a0 : Args := ⟨desc, value, scratch, size⟩

def e0 : Machine.Env := env Image.ssz_serialize_size (args a0) dataF

/-- The value of the witness ends far below 2^56. -/
theorem value_end : value + valueExtent mW desc value ≤ 2 ^ 56 := by decide +kernel

theorem entryW : entry mW a0 := by
  have T := Ssz.RISCV64.ssz_hash_tree_root.Witness.entryW
  refine ⟨T.1, T.2.1, by show size % 8 = 0; unfold size B; decide,
    by show Fits size 8; unfold Fits size B; decide, ?_,
    inputs size 8 (by unfold size value desc B; omega), ?_,
    by show desc + (descriptorAt mW desc).size < 2 ^ 64; rw [size_eq]; unfold desc B; decide, value_end⟩
  · show Apart size 8 scratch (scratchSize mW scratch)
    rw [ss_eq]; unfold Apart size scratch B; decide
  · show ApartFromInputs mW desc value scratch (scratchSize mW scratch)
    rw [ss_eq]; exact inputs _ _ (by unfold scratch value desc B; omega)

theorem data_range (p : Crypto.Baseline.Address) (hp : readable mW a0 p ∨ writable mW a0 p) :
    B ≤ p.toNat ∧ p.toNat < B + 0x1000 := by
  rcases hp with r | w
  · rcases r with d | v | s
    · have h : Within desc (descriptorAt mW desc).size p := d
      rw [size_eq] at h; unfold Within desc at h; omega
    · have := value_range p v; unfold value at this; omega
    · simp only [Within, a0, scratch] at s; omega
  · rcases w with r | s
    · simp only [Within, a0, size] at r; omega
    · have h : Within scratch (scratchSize mW scratch) p := s
      rw [ss_eq] at h; unfold Within scratch at h; omega

theorem adm0 : machine.admissible e0 mW a0 := by
  show MachineL.Admissible _ _ _ _ _ e0 mW
  rw [← env_mem Image.ssz_serialize_size (args a0)]
  apply admissibleBig _ _ _ (by unfold bound; decide) (by decide)
  · intro x hx; simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : readable mW a0 p ∨ writable mW a0 p := by
      rw [← env_mem Image.ssz_serialize_size (args a0)]; exact hp
    have := data_range p hp'
    unfold dataLo dataHi; unfold B at this
    omega

/-- The contract entry and the admissible entry of the RISC-V machine of
`ssz_serialize_size.equal` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, mW, a0, entryW, adm0⟩

end Ssz.RISCV64.ssz_serialize_size.Witness
