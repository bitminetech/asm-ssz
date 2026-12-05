import SszProofs.RISCV64.ssz_verify_merkle_proof.Main
import SszProofs.RISCV64.ssz_get_generalized_index.Board

/-! Non-vacuity of the RISC-V `ssz_verify_merkle_proof` contract: one concrete entry
(generalized index 2, a branch of one node) meets both the contract entry and the
admissible entry assumptions of the machine of `equal`. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof.Example

open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within Apart Fits RootBuffer GindexBuffer BranchHeader u64At branchSize branchOffset branchCount)
open Ssz.RISCV64.Example (env dataLo dataHi wordData env_u64 admissible)

set_option maxRecDepth 100000

def leafA : Nat := 0x80100100
def rootA : Nat := 0x80100140
def gixA : Nat := 0x80100180
def branchA : Nat := 0x80100200
def validA : Nat := 0x80100300

/-- The generalized index 2 and the `Branch` header (size 56, offset 24, count 1). -/
def words : List (Nat × Nat) :=
  [(gixA, 2), (branchA, 56), (branchA + 8, 24), (branchA + 16, 1)]

def a0 : Args := ⟨leafA, branchA, gixA, rootA, validA⟩

def e0 : Machine.Env := env Image.ssz_verify_merkle_proof (args a0) (wordData words)

def m0 : Bytes := fun p => e0.cpu.mem.read8 p

theorem word (a v : Nat) (hv : v < 2 ^ 64) (hin : dataLo ≤ a ∧ a + 8 ≤ dataHi)
    (h : ∀ i, i < 8 → wordData words (a + i) = BitVec.ofNat 8 (v / 256 ^ i)) :
    u64At m0 a = v := env_u64 _ _ _ a v hv hin h

theorem size_eq : branchSize m0 branchA = 56 :=
  word branchA 56 (by decide) (by decide) (by decide)
theorem offset_eq : branchOffset m0 branchA = 24 :=
  word (branchA + 8) 24 (by decide) (by decide) (by decide)
theorem count_eq : branchCount m0 branchA = 1 :=
  word (branchA + 16) 1 (by decide) (by decide) (by decide)

theorem entry0 : entry m0 a0 := by
  refine ⟨⟨by decide, by unfold Fits; decide⟩, ⟨by decide, by unfold Fits; decide⟩,
    ⟨by decide, by unfold Fits; decide⟩, ?_, by decide, by unfold Fits; decide, ?_, ?_, ?_, ?_⟩
  · show BranchHeader m0 branchA
    unfold BranchHeader
    rw [offset_eq, count_eq, size_eq]
    exact ⟨by decide, by decide, by decide, by decide, by unfold Fits; decide⟩
  all_goals (simp only [Apart, a0, leafA, rootA, gixA, branchA, validA, size_eq]; decide)

theorem adm0 : Adm e0 m0 a0 := by
  apply MachineL.Admissible.ofMachine
  apply admissible _ _ _ (by unfold bound; decide) (by decide)
  · intro x hx; simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [readable, writable, branchBytes, a0, offset_eq, count_eq, Within] at hp
    unfold dataLo dataHi
    unfold leafA rootA gixA branchA validA at hp
    omega

/-- The contract entry and the RISC-V entry assumptions of `ssz_verify_merkle_proof` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m0, a0, entry0, adm0⟩

end Ssz.RISCV64.ssz_verify_merkle_proof.Example
