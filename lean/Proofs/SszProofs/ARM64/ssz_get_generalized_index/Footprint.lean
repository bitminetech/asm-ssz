import SszProofs.ARM64.ssz_get_generalized_index.Run

/-!
The events of `ssz_get_generalized_index` (`traceOf`): SP as stack point, no
call target, 8-byte loads of readable bytes, one 8-byte store at `gindex`; and
their number.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

/-- One access of the call: a load of 8 readable bytes or the store of `gindex`. -/
def AccOk (m : Crypto.Baseline.Memory) (a : Args) (acc : DataAccess) : Prop :=
  (acc.write = false ∧ acc.bytes = 8 ∧ ∃ x, acc.address = BitVec.ofNat 64 x ∧ Rd m a.type a.path x) ∨
    (acc.write = true ∧ acc.bytes = 8 ∧ acc.address = BitVec.ofNat 64 a.gindex)

theorem evs_ok {C : Ctx} {m : Crypto.Baseline.Memory} {a : Args} {xs : List MEv} (h : LoadsOk m a.type a.path xs) :
    ∀ ev ∈ evs C xs, ev.low = C.sp ∧ ev.target = none ∧ ∀ acc ∈ ev.accesses, AccOk m a acc := by
  intro ev hev
  simp only [evs, List.mem_map] at hev
  obtain ⟨⟨o, x⟩, hx, rfl⟩ := hev
  cases x with
  | none => exact ⟨rfl, rfl, by simp [toEv, pl, ev]⟩
  | some y =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [toEv, ld, ev, List.mem_singleton]
    rintro acc rfl
    obtain ⟨z, hz, hr⟩ := h y (List.mem_filterMap.mpr ⟨(o, some y), hx, rfl⟩)
    exact Or.inl ⟨rfl, rfl, z, hz, hr⟩

theorem fin_ok (C : Ctx) (m : Crypto.Baseline.Memory) (a : Args) (o : Out) :
    ∀ ev ∈ finEvs C o (BitVec.ofNat 64 a.gindex), ev.low = C.sp ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, AccOk m a acc := by
  have ps : ∀ os, ∀ ev ∈ evs C (Ps os), ev.low = C.sp ∧ ev.target = none ∧ ∀ acc ∈ ev.accesses, AccOk m a acc :=
    fun os => evs_ok (loadsOk_ps os)
  cases o with
  | done l =>
    simp only [finEvs]
    split
    · intro ev hev
      simp only [List.mem_append, List.mem_cons] at hev
      rcases hev with h | rfl | h
      · exact ps _ ev h
      · refine ⟨rfl, rfl, ?_⟩
        simp only [ev, List.mem_singleton]
        rintro acc rfl
        exact Or.inr ⟨rfl, rfl, rfl⟩
      · exact ps _ ev h
    · exact ps _
  | fail o => exact ps _
  | next _ => intro ev hev; simp [finEvs] at hev

theorem trace_ok {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (he : entry m a) :
    ∀ ev ∈ traceOf (ctxOf e) a (rdR m a) (pathCount m a.path), ev.low = e.state.sp ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, AccOk m a acc := by
  obtain ⟨desc, inv0, lrel0⟩ := start_rel he
  obtain ⟨lo, _⟩ := loop_sim (w_of he) (pathCount m a.path) (pathCount m a.path + 1) (k := 0) (by omega)
    (by omega) (by omega) inv0 lrel0
  intro ev hev
  simp only [traceOf, List.mem_append] at hev
  rcases hev with h | h
  · exact evs_ok (loadsOk_append (pro_loads he) lo) ev h
  · exact fin_ok _ m a _ ev h

theorem fin_len (C : Ctx) (o : Out) (x2 : BitVec 64) : (finEvs C o x2).length ≤ 4 := by
  cases o with
  | done l => simp only [finEvs]; split <;> simp [evs, Ps]
  | fail o => simp [finEvs, evs, Ps]
  | next _ => simp [finEvs]

theorem trace_len (C : Ctx) (a : Args) (rd : BitVec 64 → BitVec 64) (count : Nat) :
    (traceOf C a rd count).length ≤ 400 * count + 420 := by
  have h1 := loop_len (proK rd (BitVec.ofNat 64 a.type) (BitVec.ofNat 64 a.path)) rd (count + 1)
    (proL rd (BitVec.ofNat 64 a.type))
  have h2 := fin_len C (loopRes rd a count).2 (BitVec.ofNat 64 a.gindex)
  simp only [traceOf, evs, List.length_append, List.length_map, proEvs, List.length_cons, List.length_nil]
  simp only [loopRes] at h2 ⊢
  omega

theorem evs_congr {C₁ C₂ : Ctx} (hb : C₁.base = C₂.base) (hs : C₁.sp = C₂.sp) (xs : List MEv) :
    evs C₁ xs = evs C₂ xs := by
  unfold evs
  apply List.map_congr_left
  intro y _
  simp only [toEv, pl, ld, ev, hb, hs]

theorem trace_congr {C₁ C₂ : Ctx} (hb : C₁.base = C₂.base) (hs : C₁.sp = C₂.sp) (a : Args)
    (rd : BitVec 64 → BitVec 64) (count : Nat) : traceOf C₁ a rd count = traceOf C₂ a rd count := by
  unfold traceOf finEvs
  rw [evs_congr hb hs]
  split
  · split <;> simp only [evs_congr hb hs, ev, hb, hs]
  · rw [evs_congr hb hs]
  · rfl

end Ssz.ARM64.ssz_get_generalized_index
