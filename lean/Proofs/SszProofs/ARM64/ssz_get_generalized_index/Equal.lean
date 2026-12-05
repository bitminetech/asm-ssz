import SszProofs.ARM64.ssz_get_generalized_index.Footprint

/-!
`Ssz.ARM64.ssz_get_generalized_index.equal`: the ARM64 `ssz_get_generalized_index`
meets its contract `Ssz.Contract.GetGeneralizedIndex.spec` under the ARM64
`Machine` (`machine`), with the instruction bound `stepBound` (64 per path step
plus 80).
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

theorem acc_byte {acc : DataAccess} {p : Address} (hp : p ∈ DataAccess.addresses acc) :
    ∃ i, i < acc.bytes ∧ p = acc.address + BitVec.ofNat 64 i := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨i, hi, rfl⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm'
  have adm := adm_of adm'
  obtain ⟨t, walk, sp, regs, mem, res⟩ := call he adm
  have gfit := he.2.2.1.2
  unfold Fits at gfit
  have tok := trace_ok (e := e) he
  refine ⟨⟨t, _, _, walk.1, rfl⟩, ?_⟩
  intro f run hexec
  obtain ⟨rfl, rfl⟩ := exec_unique hexec walk
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ _ hp => hp.elim, ?_, ?_, ?_⟩, walk.back, sp, ?_, regs 18 (by omega) (by omega)⟩
  · erw [project_status, project_after]
    generalize (f.readReg64 (x 0)).toNat = st at res ⊢
    generalize (fun p => f.mem.read8 p) = af at res ⊢
    refine (Ssz.Proofs.Reference.GindexWalk.result_iff_walk m a he.1 st af).mpr ?_
    unfold WalkResult at res
    generalize gindexWalk (descriptorAt m a.type) (pathSteps m a.path) = gw at res ⊢
    cases gw <;> exact res
  · intro p hp
    erw [project_writes] at hp
    obtain ⟨ev, hev, _, acc, hacc, hw, hpa, _, _⟩ := data_of hp
    rcases (tok ev hev).2.2 acc hacc with ⟨hr, _⟩ | ⟨_, hb, ha⟩
    · rw [hr] at hw; cases hw
    · obtain ⟨i, hi, rfl⟩ := acc_byte hpa
      rw [ha]; rw [hb] at hi
      exact within_offset_nat (by omega) hi
  · intro p hp
    erw [project_reads] at hp
    obtain ⟨ev, hev, _, acc, hacc, hw, hpa, _, _⟩ := data_of hp
    rcases (tok ev hev).2.2 acc hacc with ⟨_, hb, x, ha, hr⟩ | ⟨hw', _⟩
    · obtain ⟨i, hi, rfl⟩ := acc_byte hpa
      rw [ha]; rw [hb] at hi
      exact Or.inl (rd_readable he hr i hi)
    · rw [hw'] at hw; cases hw
  · intro p hp _
    erw [project_after]
    exact mem p hp
  · intro c hc
    erw [project_calls] at hc
    simp only [calls, List.mem_filterMap, List.mem_filter] at hc
    obtain ⟨ev, ⟨hev, _⟩, hname⟩ := hc
    rw [(tok ev hev).2.1] at hname
    cases hname
  · erw [project_stack]
    apply foldl_max_le _ _ _ (Nat.zero_le _)
    intro v hv
    simp only [List.mem_map, List.mem_filter] at hv
    obtain ⟨ev, ⟨hev, _⟩, rfl⟩ := hv
    rw [(tok ev hev).1, BitVec.sub_self]
    simp
  · erw [project_steps]
    exact trace_len _ _ _ _
  · intro k h1 h2
    exact regs k (by omega) (by omega)

end Ssz.ARM64.ssz_get_generalized_index
