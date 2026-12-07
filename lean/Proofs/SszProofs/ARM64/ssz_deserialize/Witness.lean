import SszProofs.ARM64.ssz_deserialize.Facts
import SszProofs.ARM64.ssz_hash_tree_root.Witness

/-!
Concrete ARM64 entry for `ssz_deserialize`, using the shared one-field Boolean
container, disjoint scratch and value, and the 4384-byte stack grant.
-/

namespace Ssz.ARM64.ssz_deserialize.Witness

open Arm64 Ssz.ARM64.Contract Crypto.ARM64.Imported
open Ssz.Contract.Deserialize Ssz.Contract.L2 Ssz.Layout
open Ssz.ARM64.MerkleWitness (desc work out m envOf stOf adm_gen dvalid size_eq)
open Ssz.ARM64.ssz_hash_tree_root.Witness (ss_eq)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def a0 : Args := ⟨desc, desc, work, out⟩

def e0 : Env := envOf 7680 desc desc work out 0 4384

theorem bl_size : byteListSize m desc = 224 := by decide +kernel
theorem bl_off : byteListOffset m desc = 48 := by decide +kernel
theorem bl_count : byteListCount m desc = 2 := by decide +kernel

theorem root_fixed : (root m a0).sszSize ≠ 0 := by decide +kernel

theorem value_size : valueExtent m a0 = 1 := by decide +kernel

theorem written_size : writtenExtent m a0 = 1 := by
  unfold writtenExtent
  rw [if_neg root_fixed]
  decide +kernel

theorem entryW : spec.entry m a0 := by
  have hval := value_size
  have hfix : (rootNode m desc).sszSize ≠ 0 := root_fixed
  refine ⟨dvalid, ?_, ?_, by decide, (fun h => (hfix h).elim), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ByteListHeader m desc
    unfold ByteListHeader Fits
    rw [bl_size, bl_off, bl_count]; unfold desc; decide
  · show work % 8 = 0 ∧ 8 ≤ scratchSize m work ∧ Fits work (scratchSize m work)
    rw [ss_eq]; unfold Fits work; decide
  · show out + valueExtent m a0 < 2 ^ 64
    rw [hval]; decide
  · show Ssz.Layout.Apart out (valueExtent m a0) work (scratchSize m work)
    rw [hval, ss_eq]; unfold Ssz.Layout.Apart; decide
  · show Ssz.Layout.Apart out (valueExtent m a0) desc (descriptorAt m desc).size
    rw [hval, size_eq]; unfold Ssz.Layout.Apart; decide
  · show Ssz.Layout.Apart out (valueExtent m a0) desc (byteListSize m desc)
    rw [hval, bl_size]; unfold Ssz.Layout.Apart; decide
  · show Ssz.Layout.Apart work (scratchSize m work) desc (descriptorAt m desc).size
    rw [ss_eq, size_eq]; unfold Ssz.Layout.Apart; decide
  · show Ssz.Layout.Apart work (scratchSize m work) desc (byteListSize m desc)
    rw [ss_eq, bl_size]; unfold Ssz.Layout.Apart; decide
  · show desc + byteListOffset m desc + byteListCount m desc ≤ 2 ^ 56
    rw [bl_off, bl_count]; decide
  · show desc + (descriptorAt m desc).size < 2 ^ 64
    rw [size_eq]; decide

theorem data_range (p : Address) (hp : readable m a0 p ∨ writable m a0 p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  rcases hp with r | w
  · rcases r with d | h | v | s | z
    · have : Ssz.Layout.Within desc (descriptorAt m desc).size p := d
      rw [size_eq] at this
      simp only [Ssz.Layout.Within, desc] at this
      omega
    · simp only [Ssz.Layout.Within, a0, desc] at h; omega
    · have : Ssz.Layout.Within (desc + byteListOffset m desc) (byteListCount m desc) p := v
      rw [bl_off, bl_count] at this
      simp only [Ssz.Layout.Within, desc] at this
      omega
    · simp only [Ssz.Layout.Within, a0, work] at s; omega
    · simp only [Ssz.Layout.Within, a0, out] at z; omega
  · rcases w with r | s
    · have hw : Ssz.Layout.Within out (writtenExtent m a0) p := r
      rw [written_size] at hw
      simp only [Ssz.Layout.Within, out] at hw
      omega
    · have : Ssz.Layout.Within work (scratchSize m work) p := s
      rw [ss_eq] at this
      simp only [Ssz.Layout.Within, work] at this
      omega

theorem admW : machine.admissible e0 m a0 := by
  show Admissible 7680 (argList a0) 4384 (readable m a0) (writable m a0) e0 m
  refine adm_gen 7680 desc desc work out 0 _ _ _ _ (by decide) rfl ?_ ?_ (fun p hp => data_range p hp)
  · intro i hi
    simp only [argList, a0, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  · intro v hv
    simp only [argList, a0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of `machine`, the shared ARM64 machine at text offset 7680. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m, a0, entryW, admW⟩

end Ssz.ARM64.ssz_deserialize.Witness
