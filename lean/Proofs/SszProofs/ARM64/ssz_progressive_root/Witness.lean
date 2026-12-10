import SszProofs.ARM64.ssz_progressive_root.WitnessMem

/-!
Non-vacuity of the ARM64 `ssz_progressive_root` contract instance (`ssz_progressive_root.equal`):
a progressive `BitList` value (one bit) with its level at depth 64 and the range (lo 0, depth 0) at
0x200600 (memory: `ProgWitness`).
-/

namespace Ssz.ARM64.ssz_progressive_root.Witness

open Arm64 Ssz.ARM64.Contract Crypto.ARM64.Imported
open Ssz.Contract.L0 Ssz.Contract.ProgressiveRoot Ssz.Layout Ssz.Reference
open Ssz.ARM64.ProgWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def a0 : Args := ⟨ctx, level, range, work, out, desc, 0, slot0⟩

def e0 : Env := envOf 1920 ctx level range work out (recursiveStack .arm64)

theorem depth_zero : depth m a0 = 0 := by decide +kernel
theorem lo_eq : lo m a0 = spineLo 0 := by decide +kernel

theorem entryW : entry m a0 := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨slotValid, Or.inl L_eq⟩, by decide, by unfold Fits; decide, by decide,
    by unfold Fits; decide, by decide +kernel, ⟨0, Nat.zero_le _, depth_zero, lo_eq⟩,
    ⟨by decide, by show workNeed (descriptorAt m desc) 0 ≤ workSize m work; rw [ws_eq]; exact need_le,
      by show Fits work (workSize m work); rw [ws_eq]; unfold Fits work; decide⟩,
    by show RootBuffer out; unfold RootBuffer Fits out; decide, ?_, ?_, by unfold Ssz.Layout.Apart levelSize; decide,
    ?_, by unfold Ssz.Layout.Apart; decide,
    ?_, shared out 32 (by unfold out; omega), shared level levelSize (by unfold level levelSize; omega),
    ?_, value_apart out 32 (by unfold out; omega), value_apart level levelSize (by unfold level; omega),
    ?_, ?_, ?_, levels_le, ?_, ?_, ?_⟩
  · show Ssz.Layout.Apart work (workSize m work) out 32
    rw [ws_eq]; unfold Ssz.Layout.Apart work out; decide
  · show Ssz.Layout.Apart work (workSize m work) level levelSize
    rw [ws_eq]; unfold Ssz.Layout.Apart work level levelSize; decide
  · show Ssz.Layout.Apart work (workSize m work) range 16
    rw [ws_eq]; unfold Ssz.Layout.Apart work range; decide
  · show ApartFromShared m ctx desc work (workSize m work)
    rw [ws_eq]; exact shared _ _ (by unfold work; omega)
  · show ApartFromValue (descriptorAt m desc) m 0 slot0 work (workSize m work)
    rw [ws_eq]; exact value_apart _ _ (by unfold work; omega)
  · show Ssz.Layout.Apart ctx 64 (ctxSha m ctx) 88
    rw [sha_eq]; unfold Ssz.Layout.Apart ctx; decide
  · show ctxZero m ctx % 8 = 0
    rw [zero_eq]; decide
  · show Ssz.Layout.Apart (ctxZero m ctx) (65 * 32) (ctxSha m ctx) 88
    rw [zero_eq, sha_eq]; unfold Ssz.Layout.Apart zero; decide
  · show Ssz.Layout.Apart desc (descriptorAt m desc).size (ctxSha m ctx) 88
    rw [size_eq, sha_eq]; unfold Ssz.Layout.Apart desc; decide
  · show ApartFromValue (descriptorAt m desc) m 0 slot0 (ctxSha m ctx) 88
    rw [sha_eq]; exact value_apart _ _ (by omega)
  · show work + workSize m work < 2 ^ 64
    rw [ws_eq]; unfold work; decide

theorem data_range (p : Address) (hp : readable m a0 p ∨ writable m a0 p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  rcases hp with r | w
  · rcases r with sh | sl | rg | sp
    · exact shared_range p sh
    · simp only [Ssz.Layout.Within, a0, level, levelSize] at sl; omega
    · simp only [Ssz.Layout.Within, a0, range] at rg; omega
    · have := span p sp; omega
  · rcases w with c | wk | wb | sh
    · simp only [Ssz.Layout.Within, a0, out] at c; omega
    · simp only [Ssz.Layout.Within, a0] at wk; rw [ws_eq] at wk; unfold work at wk; omega
    · simp only [walkBytes, Ssz.Layout.Within, a0, level] at wb; omega
    · exact sha_range p sh

theorem admW : (machine spec 1920 MerkleRec.progArgs).admissible e0 m a0 := by
  show Admissible 1920 (MerkleRec.progArgs a0) (recursiveStack .arm64) (readable m a0) (writable m a0) e0 m
  refine adm_gen 1920 ctx level range work out _ _ _ _ stack_le rfl ?_ ?_ (fun p hp => data_range p hp)
  · intro i hi
    simp only [MerkleRec.progArgs, a0, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  · intro v hv
    simp only [MerkleRec.progArgs, a0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Non-vacuity: an environment exists that meets the entry conditions and `Admissible`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ (machine spec 1920 MerkleRec.progArgs).admissible e m a :=
  ⟨e0, m, a0, entryW, admW⟩

end Ssz.ARM64.ssz_progressive_root.Witness
