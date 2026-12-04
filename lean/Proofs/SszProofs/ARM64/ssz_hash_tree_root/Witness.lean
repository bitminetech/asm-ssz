import SszProofs.ARM64.ssz_hash_tree_root.Equal
import SszProofs.ARM64.ssz_level_root.WitnessMem

/-!
Non-vacuity of the ARM64 `ssz_hash_tree_root` contract instance (`ssz_hash_tree_root.equal`):
one concrete entry meets the contract's entry conditions and the admissible assumptions
of `machineA` (memory: `MerkleWitness`).

Placement of `MerkleWitness`: the text at 0x100000 (a multiple of 8), the descriptor of a
container with one `Boolean` field at 0x200000 (224 bytes), the value at 0x200400 (1 byte),
the scratch at 0x200800 with size word 512, `root` at 0x200a00, SP = 0x300000 with the
4960-byte stack region.
-/

namespace Ssz.ARM64.ssz_hash_tree_root.Witness

open Arm64 Ssz.ARM64.Contract Crypto.ARM64.Imported
open Ssz.Contract.HashTreeRoot Ssz.Contract.L2 Ssz.Layout
open Ssz.ARM64.MerkleWitness (desc work out m envOf stOf adm_gen dvalid size_eq)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def value : Nat := 0x200400

def a0 : Args := ⟨desc, value, work, out⟩

def e0 : Env := envOf 6416 desc value work out 0 4960

theorem ss_eq : scratchSize m work = 512 := by decide +kernel

theorem ext_eq : topExtent (descriptorAt m desc) m (descriptorAt m desc).root value = 1 := by decide +kernel

theorem value_some : (valueOf m desc value).isSome = true := by decide +kernel

theorem typed : TypedValue m desc value := by
  refine ⟨dvalid, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp value_some
  refine ⟨v, ?_⟩
  show value % 8 = 0 ∧ value + topExtent (descriptorAt m desc) m (descriptorAt m desc).root value < 2 ^ 64 ∧
    readTop (descriptorAt m desc) m (descriptorAt m desc).root value = some v
  rw [ext_eq]
  exact ⟨by decide, by decide, hv⟩

theorem value_span (p : Address) (hp : valueBytes m desc value p) : 0x200400 ≤ p.toNat ∧ p.toNat < 0x200401 := by
  have : Ssz.Layout.Within value (topExtent (descriptorAt m desc) m (descriptorAt m desc).root value) p := hp
  rw [ext_eq] at this
  simpa [Ssz.Layout.Within, value] using this

theorem entryW : spec.entry m a0 := by
  refine ⟨typed, ?_, by show RootBuffer out; unfold RootBuffer Fits out; decide, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, ?_⟩
  · show work % 8 = 0 ∧ 8 ≤ scratchSize m work ∧ Fits work (scratchSize m work)
    rw [ss_eq]; unfold Fits work; decide
  · show Ssz.Layout.Apart out 32 work (scratchSize m work)
    rw [ss_eq]; unfold Ssz.Layout.Apart out work; decide
  · show Ssz.Layout.Apart out 32 desc (descriptorAt m desc).size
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
  · show work + scratchSize m work < 2 ^ 64
    rw [ss_eq]; unfold work; decide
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

theorem admW : machineA.admissible e0 m a0 := by
  refine ⟨?_, by decide⟩
  show Admissible 6416 (argList a0) 4960 (readable m a0) (writable m a0) e0 m
  refine adm_gen 6416 desc value work out 0 _ _ _ _ (by decide) rfl ?_ ?_ (fun p hp => data_range p hp)
  · intro i hi
    simp only [argList, a0, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  · intro v hv
    simp only [argList, a0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of `machineA`, the ARM64 machine of `ssz_hash_tree_root` with an 8 byte
aligned load address. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machineA.admissible e m a :=
  ⟨e0, m, a0, entryW, admW⟩

end Ssz.ARM64.ssz_hash_tree_root.Witness
