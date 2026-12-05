import SszProofs.RISCV64.ssz_deserialize.MachineSpec
import SszProofs.RISCV64.ssz_deserialize_size.Witness

/-! Non-vacuity with the same one-Boolean container and serialized byte as the size wrapper. -/

namespace Ssz.RISCV64.ssz_deserialize.Witness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.Deserialize
open Ssz.Reference
open Ssz.RISCV64.MerkleWitness (B desc admissibleBig)
open Ssz.RISCV64.Example (dataLo dataHi env)
open Ssz.RISCV64.ssz_deserialize_size.Witness (serialized scratch mD dataD env_memD ss_eq dsz_eq bl_eq)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def value : Nat := B + 0xa00

def a0 : Args := ⟨desc, serialized, scratch, value⟩

def e0 : Machine.Env := env Image.ssz_deserialize (args a0) dataD

theorem root_fixed : (root mD a0).sszSize = 1 := by decide +kernel

theorem root_mem : (root mD a0).memSize = 1 := by decide +kernel

theorem extent : valueExtent mD a0 = 1 := by unfold valueExtent; rw [root_fixed, root_mem]; rfl

theorem written : writtenExtent mD a0 = 1 := by unfold writtenExtent; rw [root_fixed]; exact root_mem

theorem entryW : entry mD a0 := by
  obtain ⟨hv, hbl, hsc, _, _, _, _, _, hst, hsb, hend, hd⟩ :=
    Ssz.RISCV64.ssz_deserialize_size.Witness.entryW
  refine ⟨hv, hbl, hsc, by decide, fun h => by rw [root_fixed] at h; contradiction, ?_, ?_, ?_, ?_,
    hst, hsb, hend, hd⟩
  · show value + valueExtent mD a0 < 2 ^ 64
    rw [extent]
    decide
  · show Apart value (valueExtent mD a0) scratch (scratchSize mD scratch)
    rw [extent, ss_eq]
    unfold Apart
    decide
  · show Apart value (valueExtent mD a0) desc (descriptorAt mD desc).size
    rw [extent, dsz_eq]
    unfold Apart
    decide
  · show Apart value (valueExtent mD a0) serialized (byteListSize mD serialized)
    rw [extent, bl_eq.1]
    unfold Apart
    decide

theorem data_range (p : Crypto.Baseline.Address) (hp : readable mD a0 p ∨ writable mD a0 p) :
    B ≤ p.toNat ∧ p.toNat < B + 0x1000 := by
  apply Ssz.RISCV64.ssz_deserialize_size.Witness.data_range
  rcases hp with r | w
  · rcases r with h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl h)
  · rcases w with h | h
    · change Within value (writtenExtent mD a0) p at h
      rw [written] at h
      apply Or.inr ∘ Or.inl
      change Within value 8 p
      exact ⟨h.1, by have := h.2; omega⟩
    · exact Or.inr (Or.inr h)

theorem adm0 : machine.admissible e0 mD a0 := by
  show MachineL.Admissible _ _ _ _ _ e0 mD
  rw [← env_memD Image.ssz_deserialize (args a0)]
  apply admissibleBig _ _ _ (by unfold bound; decide) (by decide)
  · intro x hx
    simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    rw [env_memD Image.ssz_deserialize (args a0)] at hp
    have := data_range p hp
    unfold dataLo dataHi
    unfold B at this
    omega

/-- A concrete fixed-size value and serialization satisfying both entry predicates. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, mD, a0, entryW, adm0⟩

end Ssz.RISCV64.ssz_deserialize.Witness
