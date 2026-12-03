import SszProofs.RISCV64.ssz_hash_pair.Equal
import SszProofs.RISCV64.ssz_get_generalized_index.Board

/-! Non-vacuity of the RISC-V `ssz_hash_pair` contract: one concrete entry
environment (a Sail machine on the scalar board with the linked image loaded)
meets both the contract entry and the RISC-V admissible entry assumptions. -/

namespace Ssz.RISCV64.ssz_hash_pair.Example

open Ssz.Contract.HashPair
open Ssz.RISCV64.Example (env dataLo dataHi wordData env_u64 admissible)

set_option maxRecDepth 100000

def ctxA : Nat := 0x80100000
def shaA : Nat := 0x80100100
def leftA : Nat := 0x80100200
def rightA : Nat := 0x80100240
def outA : Nat := 0x80100280

def words : List (Nat × Nat) := [(ctxA + 32, shaA), (shaA, 88), (shaA + 8, 24), (shaA + 16, 64)]

def a0 : Args := ⟨ctxA, leftA, rightA, outA⟩

def e0 : Machine.Env := env Image.ssz_hash_pair (args a0) (wordData words)

def m0 : Bytes := fun p => e0.cpu.mem.read8 p

theorem word (a v : Nat) (hv : v < 2 ^ 64) (hin : dataLo ≤ a ∧ a + 8 ≤ dataHi)
    (h : ∀ i, i < 8 → wordData words (a + i) = BitVec.ofNat 8 (v / 256 ^ i)) :
    Ssz.Layout.u64At m0 a = v := env_u64 _ _ _ a v hv hin h

theorem sha_eq : sha m0 a0 = shaA :=
  word (ctxA + 32) shaA (by decide) (by decide) (by decide)

theorem entry0 : entry m0 a0 := by
  refine ⟨by decide, by unfold Ssz.Layout.Fits; decide, ?_, ⟨by decide, by unfold Ssz.Layout.Fits; decide⟩,
    ⟨by decide, by unfold Ssz.Layout.Fits; decide⟩, ⟨by decide, by unfold Ssz.Layout.Fits; decide⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try rw [sha_eq]
  · exact ⟨by decide, by unfold Ssz.Layout.Fits; decide, word shaA 88 (by decide) (by decide) (by decide),
      word (shaA + 8) 24 (by decide) (by decide) (by decide), word (shaA + 16) 64 (by decide) (by decide) (by decide)⟩
  all_goals unfold Ssz.Layout.Apart a0; decide

theorem adm0 : Adm e0 m0 a0 := by
  apply MachineL.Admissible.ofMachine
  apply admissible _ _ _ (by unfold bound; decide) (by decide)
  · intro x hx; simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [readable, writable, sha_eq, Ssz.Layout.Within] at hp
    unfold dataLo dataHi
    unfold a0 ctxA shaA leftA rightA outA at hp
    dsimp only at hp
    omega

/-- The contract entry and the RISC-V entry assumptions of `ssz_hash_pair` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m0, a0, entry0, adm0⟩

end Ssz.RISCV64.ssz_hash_pair.Example
