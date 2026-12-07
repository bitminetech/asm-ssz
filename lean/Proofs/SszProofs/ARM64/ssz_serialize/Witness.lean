import SszProofs.ARM64.ssz_serialize.Equal
import SszProofs.ARM64.ssz_serialize_size.Witness

/-!
Non-vacuity of the ARM64 `ssz_serialize` contract instance (`ssz_serialize.equal_of_enc`): one
concrete entry meets the contract's entry conditions and the admissible assumptions of
`machine` (memory: `MerkleWitness`).

Placement of `MerkleWitness`: the text at 0x100000, the descriptor of a container with one
`Boolean` field at 0x200000, the value at 0x200400 (1 byte), the scratch at 0x200800 with
size word 512, `serialized` at 0x200300, whose size word is 88 (the `sha` header word of
`ssz_child_level.Example`), SP = 0x300000 with the 1872-byte stack region.
-/

namespace Ssz.ARM64.ssz_serialize.Witness

open Arm64 Ssz.ARM64.Contract Crypto.ARM64.Imported
open Ssz.Contract.Serialize Ssz.Contract.L2 Ssz.Layout
open Ssz.ARM64.MerkleWitness (desc work m envOf stOf adm_gen dvalid size_eq)
open Ssz.ARM64.ssz_hash_tree_root.Witness (value ss_eq typed value_span)
open Ssz.ARM64.ssz_serialize_size.Witness (value_end)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def ser : Nat := 0x200300

def a0 : Args := ⟨desc, value, work, ser⟩

def e0 : Env := envOf 4880 desc value work ser 0 1872

theorem os_eq : outSize m a0 = 88 := by decide +kernel

theorem entryW : spec.entry m a0 := by
  refine ⟨typed, ?_, by show ser % 8 = 0; unfold ser; decide, by rw [os_eq]; decide,
    by rw [os_eq]; show ser + 88 < 2 ^ 64; unfold ser; decide, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, value_end⟩
  · show work % 8 = 0 ∧ 8 ≤ scratchSize m work ∧ Fits work (scratchSize m work)
    rw [ss_eq]; unfold Fits work; decide
  · show Ssz.Layout.Apart ser (outSize m a0) work (scratchSize m work)
    rw [ss_eq, os_eq]; unfold Ssz.Layout.Apart ser work; decide
  · show Ssz.Layout.Apart ser (outSize m a0) desc (descriptorAt m desc).size
    rw [size_eq, os_eq]; unfold Ssz.Layout.Apart ser desc; decide
  · intro p hp w
    have := value_span p hp
    rw [os_eq] at w
    simp only [Ssz.Layout.Within, a0, ser] at w
    omega
  · show Ssz.Layout.Apart work (scratchSize m work) desc (descriptorAt m desc).size
    rw [ss_eq, size_eq]; unfold Ssz.Layout.Apart work desc; decide
  · intro p hp w
    have := value_span p hp
    simp only [Ssz.Layout.Within, a0] at w
    rw [ss_eq] at w; unfold work at w
    omega
  · show desc + (descriptorAt m desc).size < 2 ^ 64
    rw [size_eq]; unfold desc; decide

theorem data_range (p : Address) (hp : readable m a0 p ∨ writable m a0 p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  rcases hp with r | w
  · rcases r with d | v | s | s
    · have : Ssz.Layout.Within desc (descriptorAt m desc).size p := d
      rw [size_eq] at this
      simp only [Ssz.Layout.Within, desc] at this
      omega
    · have := value_span p v; omega
    · simp only [Ssz.Layout.Within, a0, work] at s; omega
    · simp only [Ssz.Layout.Within, a0, ser] at s; omega
  · rcases w with r | s
    · have : Ssz.Layout.Within ser (outSize m a0) p := r
      rw [os_eq] at this
      simp only [Ssz.Layout.Within, ser] at this; omega
    · have : Ssz.Layout.Within work (scratchSize m work) p := s
      rw [ss_eq] at this
      simp only [Ssz.Layout.Within, work] at this
      omega

theorem admW : machine.admissible e0 m a0 := by
  show Admissible 4880 (argList a0) 1872 (readable m a0) (writable m a0) e0 m
  refine adm_gen 4880 desc value work ser 0 _ _ _ _ (by decide) rfl ?_ ?_ (fun p hp => data_range p hp)
  · intro i hi
    simp only [argList, a0, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  · intro v hv
    simp only [argList, a0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of `machine`, the shared ARM64 machine at text offset 4880. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m, a0, entryW, admW⟩

end Ssz.ARM64.ssz_serialize.Witness
