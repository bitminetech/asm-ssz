import SszProofs.ARM64.ssz_value_level.Result
import SszProofs.ARM64.ssz_value_level.OkR
import SszProofs.ARM64.Projection
import SszProofs.Reference.ValueLevelWalk
import SszProofs.Reference.LevelBelow

/-!
`ssz_value_level` on ARM64 against its contract `Ssz.Contract.ValueLevel.spec`
under the ARM64 `Machine` (`machine`), with the instruction bound 60.

`equal_of` is `spec.Equal .arm64 stepBound machine` with one more entry
hypothesis, `LevelFits64`: every field of the reference `Level` is below 2^64.
`level_fits` derives it from the entry (the reference lemma
`LevelBounds.value_level_walk_below`, under the strict `SlotFits`), so `equal`
holds with no extra hypothesis.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ValueLevel Ssz.Contract.L0
open Ssz.Layout (u64At HoldsLevel HoldsU64 Level)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The ARM64 instruction bound: the longest path has 58 instructions. -/
def stepBound (_ : Crypto.Baseline.Memory) (_ : Args) : Nat := 60

/-- Every field of the reference `Level` is below 2^64. -/
def LevelFits64 (m : Crypto.Baseline.Memory) (a : Args) : Prop := ∀ k, k < 10 → lvN (W m a) k < 2 ^ 64

theorem mem_addr_within {acc : DataAccess} {p : BitVec 64} (h : p ∈ DataAccess.addresses acc) :
    Within acc.address acc.bytes p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  unfold Within
  rw [address_delta, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem lv_writable (he : entry m a) (adm : Adm e m a) {p : BitVec 64} (h : Within (Lv e.state) 80 p) :
    writable m a p := by
  rw [Lv, reg3 adm, within_nat_iff (by have := lvl_fits he; omega)] at h
  unfold writable Ssz.Layout.Within at *
  unfold Ssz.Layout.levelSize; omega

theorem lv_perm (he : entry m a) (adm : Adm e m a) : LvPerm e.state := fun p h =>
  (adm.writePerm p (lv_writable he adm h)).2

theorem holds_of (he : entry m a) (adm : Adm e m a) (fits : LevelFits64 m a) {f : State}
    (lv : LvHolds f.mem (Lv e.state) (GV e.state)) : HoldsLevel (fun p => f.mem.read8 p) a.level (W m a) := by
  have ag := agreeV he adm
  have hk : ∀ k, k < 10 → HoldsU64 (fun p => f.mem.read8 p) (a.level + 8 * k) (lvN (W m a) k) := by
    intro k hk
    refine ⟨fits k hk, ?_⟩
    rw [u64At_read64 _ f.mem (fun _ => rfl), ← off_ofNat, ← reg3 adm]
    have := lv k hk
    unfold fld at this
    rw [this, ag k hk, toNat_ofNat_lt (fits k hk)]
  exact ⟨hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide),
    hk 5 (by decide), hk 6 (by decide), hk 7 (by decide), hk 8 (by decide), hk 9 (by decide)⟩

/-- The call: its walk, events and return state. -/
theorem run_of (he : entry m a) (adm : Adm e m a) :
    ∃ f, Walk e.base e.sha (ret e) e.state f (trOf e.base e.state) ∧ VOut e.base e.sha e.state f (GV e.state) :=
  vrun adm.linked adm.running adm.pc (lv_perm he adm) (ok_of he adm)

end

theorem equal_of : ∀ e m a, spec.entry m a → LevelFits64 m a → machine.admissible e m a →
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .arm64 stepBound (machine.stack e) m a run ∧
      machine.returned e f := by
  intro e m a he fits adm'
  have adm := adm_of adm'
  obtain ⟨f, walk, out⟩ := run_of he adm
  refine ⟨⟨f, _, trOf e.base e.state, walk.1, rfl⟩, ?_⟩
  intro f' run hexec
  obtain ⟨rfl, rfl⟩ := exec_unique hexec walk
  have good := trOf_good (base := e.base) (okR_of he adm)
  have x0 : (f'.readReg64 (x 0)).toNat = 0 := by
    have h : f'.readReg64 (x 0) = 0#64 := out.x0
    rw [h]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · erw [project_status, project_after]
    refine (ValueLevelWalk.ValueLevel.result_iff_walk m a _ _ he).mpr ⟨x0, ?_⟩
    exact holds_of he adm fits out.lv
  · intro p hp
    erw [project_writes] at hp
    obtain ⟨ev, hev, -, acc, hacc, hw, hpa, -, -⟩ := data_of hp
    exact lv_writable he adm (((good ev hev).acc acc hacc).1 hw p (mem_addr_within hpa))
  · intro p hp
    erw [project_reads] at hp
    obtain ⟨ev, hev, -, acc, hacc, hw, hpa, -, -⟩ := data_of hp
    exact Or.inl (((good ev hev).acc acc hacc).2 hw p (mem_addr_within hpa))
  · intro p h1 _
    erw [project_after]
    beta_reduce
    rw [out.ctx.same p (fun h => h1 (lv_writable he adm h)), adm.memory]
  · intro _ p hp
    exact hp.elim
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
  · erw [project_steps]
    exact trOf_len e.base e.state
  · refine ⟨walk.back, out.ctx.sp, fun k h1 h2 => ?_, out.ctx.regs 18#5 rfl⟩
    have hk : (BitVec.ofNat 5 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    exact out.ctx.regs (BitVec.ofNat 5 k) (by rw [hk]; simp [frzR, frz]; omega)

/-- Under the contract entry every field of the reference `Level` is below 2^64. -/
theorem level_fits {m : Crypto.Baseline.Memory} {a : Args} (he : spec.entry m a) : LevelFits64 m a := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := LevelBounds.value_level_walk_below m a he
  intro k hk
  interval_cases k
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem equal : spec.Equal .arm64 stepBound machine :=
  fun e m a he adm => equal_of e m a he (level_fits he) adm

end Ssz.ARM64.ssz_value_level
