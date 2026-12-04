import SszProofs.ARM64.ssz_serialize_size.Equal
import SszProofs.ARM64.ssz_hash_tree_root.Witness

/-!
Non-vacuity of the ARM64 `ssz_serialize_size` contract instance (`ssz_serialize_size.equal`):
one concrete entry meets the contract's entry conditions and the admissible assumptions of
`machine` (memory: `MerkleWitness`).

Placement of `MerkleWitness`: the text at 0x100000, the descriptor of a container with one
`Boolean` field at 0x200000, the value at 0x200400 (1 byte), the scratch at 0x200800 with
size word 512, `size` at 0x200a00, SP = 0x300000 with the 1872-byte stack region.
-/

namespace Ssz.ARM64.ssz_serialize_size.Witness

open Arm64 Ssz.ARM64.Contract Crypto.ARM64.Imported
open Ssz.Contract.SerializeSize Ssz.Contract.L2 Ssz.Layout
open Ssz.ARM64.MerkleWitness (desc work out m envOf stOf adm_gen dvalid size_eq)
open Ssz.ARM64.ssz_hash_tree_root.Witness (value ss_eq typed value_span)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def a0 : Args := ⟨desc, value, work, out⟩

def e0 : Env := envOf 928 desc value work out 0 1872

theorem tv_some : (typedValue m desc value).isSome = true := by decide +kernel

theorem fits_ok : (match EthLib.Serialization.Ssz.serialize ((typedValue m desc value).get tv_some).1
    ((typedValue m desc value).get tv_some).2 with
    | .ok b => decide (b.size < 2 ^ 32)
    | .error _ => false) = true := by decide +kernel

/-- The encoding of the witness value fits. -/
theorem encFits : EncodingFits m desc value := by
  have h := fits_ok
  generalize hs : EthLib.Serialization.Ssz.serialize ((typedValue m desc value).get tv_some).1
    ((typedValue m desc value).get tv_some).2 = r at h
  cases r with
  | error _ => cases h
  | ok b => exact ⟨_, _, b, (Option.some_get tv_some).symm, hs, by simpa using h⟩

theorem entryW : spec.entry m a0 := by
  refine ⟨typed, encFits, ?_, by show out % 8 = 0; unfold out; decide,
    by show Fits out 8; unfold Fits out; decide, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · show work % 8 = 0 ∧ 8 ≤ scratchSize m work ∧ Fits work (scratchSize m work)
    rw [ss_eq]; unfold Fits work; decide
  · show Ssz.Layout.Apart out 8 work (scratchSize m work)
    rw [ss_eq]; unfold Ssz.Layout.Apart out work; decide
  · show Ssz.Layout.Apart out 8 desc (descriptorAt m desc).size
    rw [size_eq]; unfold Ssz.Layout.Apart out desc; decide
  · intro p hp w
    have := value_span p hp
    simp only [Ssz.Layout.Within, a0, out] at w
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
  · rcases r with d | v | s
    · have : Ssz.Layout.Within desc (descriptorAt m desc).size p := d
      rw [size_eq] at this
      simp only [Ssz.Layout.Within, desc] at this
      omega
    · have := value_span p v; omega
    · simp only [Ssz.Layout.Within, a0, work] at s; omega
  · rcases w with r | s
    · simp only [Ssz.Layout.Within, a0, out] at r; omega
    · have : Ssz.Layout.Within work (scratchSize m work) p := s
      rw [ss_eq] at this
      simp only [Ssz.Layout.Within, work] at this
      omega

theorem admW : machine.admissible e0 m a0 := by
  show Admissible 928 (argList a0) 1872 (readable m a0) (writable m a0) e0 m
  refine adm_gen 928 desc value work out 0 _ _ _ _ (by decide) rfl ?_ ?_ (fun p hp => data_range p hp)
  · intro i hi
    simp only [argList, a0, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  · intro v hv
    simp only [argList, a0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of `machine`, the shared ARM64 machine at text offset 928. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m, a0, entryW, admW⟩

end Ssz.ARM64.ssz_serialize_size.Witness
