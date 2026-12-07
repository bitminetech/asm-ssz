import SszProofs.RISCV64.ssz_level_root.Witness
import SszReference.Contract.ssz_level_leaf

/-! Non-vacuity of the RISC-V `ssz_level_leaf` contract: one concrete entry meets the
contract entry and the admissible entry of the machine of `ssz_level_leaf.equal`
(`MerkleRec.Leaf.machine` at `recursiveStack .riscv64`).

The memory is that of `ssz_level_root.Witness`; the index word at B + 0x580 holds 0. The
level is in fields mode (not packed), so the work conjuncts of the entry are used. -/

namespace Ssz.RISCV64.ssz_level_leaf.Witness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L0
open Ssz.Contract.LevelLeaf
open Ssz.Reference
open Ssz.RISCV64.MerkleWitness
open Ssz.RISCV64.Example (env dataLo dataHi)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def a0 : Args := ⟨ctx, level, index, work, out, desc, 0, slot0⟩

def e0 : Machine.Env := env Image.ssz_level_leaf (MerkleRec.Leaf.args a0) dataF

theorem need_le : max 8 (leafWorkNeed (descriptorAt mW desc) 0) ≤ 512 := by decide +kernel

theorem idx_lt : idx mW a0 < (L mW a0).count := by decide +kernel

theorem entryW : entry mW a0 := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨slotValid, Or.inl L_eq⟩, by decide, by unfold Fits; decide, by decide,
    by unfold Fits; decide, idx_lt, fun _ => ⟨⟨by decide,
      by show max 8 (leafWorkNeed (descriptorAt mW desc) 0) ≤ workSize mW work; rw [ws_eq]; exact need_le,
      by show Fits work (workSize mW work); rw [ws_eq]; unfold Fits work B; decide⟩, ?_, ?_, ?_, ?_, ?_⟩,
    by show RootBuffer out; unfold RootBuffer Fits out B; decide, by unfold Apart levelSize; decide,
    by unfold Apart; decide,
    shared out 32 (by unfold out B; omega), shared level levelSize (by unfold level levelSize B; omega),
    value_apart out 32 (by unfold out B; omega), value_apart level levelSize (by unfold level B; omega),
    ?_, ?_, ?_, levels_le, ?_, ?_, fun _ => ?_⟩
  · show Apart work (workSize mW work) out 32
    rw [ws_eq]; unfold Apart work out B; decide
  · show Apart work (workSize mW work) level levelSize
    rw [ws_eq]; unfold Apart work level levelSize B; decide
  · show Apart work (workSize mW work) index 8
    rw [ws_eq]; unfold Apart work index B; decide
  · show ApartFromShared mW ctx desc work (workSize mW work)
    rw [ws_eq]; exact shared _ _ (by unfold work B; omega)
  · show ApartFromValue (descriptorAt mW desc) mW 0 slot0 work (workSize mW work)
    rw [ws_eq]; exact value_apart _ _ (by unfold work B; omega)
  · show Apart ctx 64 (ctxSha mW ctx) 88
    rw [sha_eq]; unfold Apart ctx B; decide
  · show ctxZero mW ctx % 8 = 0
    rw [zero_eq]; decide
  · show Apart (ctxZero mW ctx) (65 * 32) (ctxSha mW ctx) 88
    rw [zero_eq, sha_eq]; unfold Apart zero B; decide
  · show Apart desc (descriptorAt mW desc).size (ctxSha mW ctx) 88
    rw [size_eq, sha_eq]; unfold Apart desc B; decide
  · show ApartFromValue (descriptorAt mW desc) mW 0 slot0 (ctxSha mW ctx) 88
    rw [sha_eq]; exact value_apart _ _ (by omega)
  · show work + workSize mW work < 2 ^ 64
    rw [ws_eq]; unfold work B; decide

theorem data_range (p : Crypto.Baseline.Address) (hp : readable mW a0 p ∨ writable mW a0 p) :
    B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  rcases hp with r | w
  · rcases r with sh | sl | ix | sp
    · exact shared_range p sh
    · change Within level 96 p at sl
      unfold Within level zero B at *
      omega
    · change Within index 8 p at ix
      unfold Within index zero B at *
      omega
    · have := span p sp; unfold zero; omega
  · rcases w with c | wk | wb | sh
    · change Within out 32 p at c
      unfold Within out zero B at *
      omega
    · obtain ⟨-, wk⟩ := wk
      change Within work (workSize mW work) p at wk
      rw [ws_eq] at wk
      unfold Within work zero B at *
      omega
    · change Within (level + 64) 16 p at wb
      unfold Within level zero B at *
      omega
    · exact sha_range p sh

theorem adm0 : (MerkleRec.Leaf.machine (recursiveStack .riscv64)).admissible e0 mW a0 := by
  show MachineL.Admissible _ _ _ _ _ e0 mW
  rw [← env_mem Image.ssz_level_leaf (MerkleRec.Leaf.args a0)]
  apply admissibleBig _ _ _ (by decide) (by decide)
  · intro x hx; simp only [MerkleRec.Leaf.args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : readable mW a0 p ∨ writable mW a0 p := by
      rw [← env_mem Image.ssz_level_leaf (MerkleRec.Leaf.args a0)]; exact hp
    have := data_range p hp'
    unfold dataLo dataHi; unfold zero B at this
    omega

/-- The contract entry and the admissible entry of the RISC-V machine of
`ssz_level_leaf.equal` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧
    (MerkleRec.Leaf.machine (recursiveStack .riscv64)).admissible e m a :=
  ⟨e0, mW, a0, entryW, adm0⟩

end Ssz.RISCV64.ssz_level_leaf.Witness
