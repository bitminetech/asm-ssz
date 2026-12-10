import SszProofs.ARM64.ssz_active_fields_word.Result
import SszProofs.ARM64.Projection

/-!
`Ssz.ARM64.ssz_active_fields_word.equal`: the ARM64 `ssz_active_fields_word` meets its contract
`Ssz.Contract.ActiveFieldsWord.spec` under the ARM64 `Machine` (`machine`), with the instruction
bound `stepBound` (13 per field record and 9).
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ActiveFieldsWord
open Ssz.Layout (u64At)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm'
  have adm := adm_of adm'
  have cr := core he
  obtain ⟨f, walk, x0, hmem, ctx, pc⟩ := run_of he adm
  obtain ⟨hC, hE, hL, hfl⟩ := reads_of he adm
  have hO : (BitVec.ofNat 64 a.out).toNat + 32 ≤ 2 ^ 64 := by
    rw [toNat_ofNat_lt (by have := cr.out_fit; omega)]; exact cr.out_fit
  have good := trAF_good (base := e.base) (S := e.state.sp) (O := BitVec.ofNat 64 a.out)
    (P := readable m a) hO e.state.mem hC hE hL hfl
  refine ⟨⟨f, _, trAF e.base e.state.sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.node)
    (BitVec.ofNat 64 a.out) e.state.mem, walk.1, rfl⟩, ?_⟩
  intro f' run hexec
  obtain ⟨rfl, rfl⟩ := exec_unique hexec walk
  have x0' : f'.readReg64 (x 0) = 0#64 := x0
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · erw [project_status, project_after]
    show _ ∧ _
    refine ⟨?_, result_of he adm hmem⟩
    rw [x0']
    rfl
  · intro p hp
    erw [project_writes] at hp
    obtain ⟨ev, hev, -, acc, hacc, hw, hpa, -, -⟩ := data_of hp
    exact (within_nat_iff cr.out_fit p).mp (((good ev hev).acc acc hacc).1 hw p (mem_addr_within hpa))
  · intro p hp
    erw [project_reads] at hp
    obtain ⟨ev, hev, -, acc, hacc, hw, hpa, -, -⟩ := data_of hp
    rcases ((good ev hev).acc acc hacc).2 hw p (mem_addr_within hpa) with h | h
    · exact Or.inl h
    · exact Or.inr ((within_nat_iff cr.out_fit p).mp h)
  · intro p h1 _
    erw [project_after]
    beta_reduce
    rw [ctx.same p (fun h => h1 ((within_nat_iff cr.out_fit p).mp h)), adm.memory]
  · intro hne
    exfalso
    apply hne
    erw [project_status, x0']
    rfl
  · intro c hc
    erw [project_calls] at hc
    simp only [calls, List.mem_filterMap, List.mem_filter] at hc
    obtain ⟨ev, ⟨hev, _⟩, hname⟩ := hc
    rw [(good ev hev).target] at hname
    cases hname
  · erw [project_stack]
    apply foldl_max_le _ _ _ (Nat.zero_le _)
    intro v hv
    simp only [List.mem_map, List.mem_filter] at hv
    obtain ⟨ev, ⟨hev, _⟩, rfl⟩ := hv
    rw [(good ev hev).low, BitVec.sub_self]
    exact Nat.zero_le _
  · erw [project_steps, trAF_length, hlen adm]
    show 13 * len m a + 9 ≤ 13 * u64At m (a.node + 8) + 9
    exact Nat.le_refl _
  · refine ⟨pc, ctx.sp, fun k h1 h2 => ?_, ctx.regs 18#5 (by decide)⟩
    have hk : (BitVec.ofNat 5 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    exact ctx.regs (BitVec.ofNat 5 k) (by rw [hk]; simp [fAF]; omega)

end Ssz.ARM64.ssz_active_fields_word
