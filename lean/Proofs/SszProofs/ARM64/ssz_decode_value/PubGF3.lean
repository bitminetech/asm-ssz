import SszProofs.ARM64.ssz_decode_value.PubGF2

/-!
Public trace, group F, pass 1: `iterVarP`, one iteration of pass 1 on a variable field for two runs.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub.PF

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields decStep decFinish)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Field `k` of run 2 is field `k` of run 1. -/
theorem fsl_get_same (p : Pr e₁ e₂ m₁ m₂ a) (hc : (nd m₁ a).kind = Ssz.Layout.kindContainer)
    {k : Nat} (hk₁ : k < (fsl m₁ a).length)
    (hk₂ : k < (fsl m₂ a).length) : (fsl m₂ a)[k] = (fsl m₁ a)[k] := by
  have h := fsl_same p hc
  have := List.getElem_of_eq h hk₂
  rw [this]

/-- One iteration of pass 1 on a variable field `k`, two runs. -/
theorem iterVarP (p : Pr e₁ e₂ m₁ m₂ a) {v k : Nat} {stf st : DState} {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (P : P41 e₁ e₂ m₁ m₂ a v stf k st u₁ evs₁ u₂ evs₂) (hkl : k < (fsl m₁ a).length)
    (hv : fieldVariable (fsl m₁ a)[k] = true)
    (next : ∀ w₁ evs₁' w₂ evs₂',
      P41 e₁ e₂ m₁ m₂ a v stf (k + 1) { st with pos := st.pos + 4 } w₁ evs₁' w₂ evs₂' →
        RestTwo e₁ e₂ w₁ w₂) :
    RestTwo e₁ e₂ u₁ u₂ := by
  have hk := P.p₁.hF.1
  have rc := refAgree_of_pr p
  have hkl₂ : k < (fsl m₂ a).length := by rw [fsl_same p hk]; exact hkl
  have hv₂ : fieldVariable (fsl m₂ a)[k] = true := by rw [fsl_get_same p hk hkl hkl₂]; exact hv
  have fend₁ := fend_of p.he₁ P.p₁.hF.1
  have fend₂ := fend_of p.he₂ P.p₂.hF.1
  obtain ⟨y₁, a₁, pc₁, q₁⟩ := var_pre p.he₁ p.A₁ fend₁ P.c₁ P.pc₁ P.p₁ hkl hv
  obtain ⟨y₂, a₂, pc₂, q₂⟩ := var_pre p.he₂ p.A₂ fend₂ P.c₂ P.pc₂ P.p₂ hkl₂ hv₂
  have hL : evVarPre e₂.base (T0 e₂).sp (S0 e₂.state) (fa m₂ a k) (decide (fv m₂ a k = 0)) =
      evVarPre e₁.base (T0 e₁).sp (S0 e₁.state) (fa m₁ a k) (decide (fv m₁ a k = 0)) := by
    rw [p.base, T0sp_eq p, S0_eq' p, fa_same p, fv_same p hk]
  rw [hL] at a₂
  refine (Two.of_eq a₁.seg a₂.seg).rest ?_
  have hLe : evVarErr e₂.base (T0 e₂).sp a.cursor a.ctx = evVarErr e₁.base (T0 e₁).sp a.cursor a.ctx := by
    rw [p.base, T0sp_eq p]
  have hLo : evVarOk e₂.base (T0 e₂).sp a.cursor a.ctx = evVarOk e₁.base (T0 e₁).sp a.cursor a.ctx := by
    rw [p.base, T0sp_eq p]
  rcases var_tailS p.he₁ p.A₁ a₁.core pc₁ q₁ hkl hv with ⟨htr, e₁'⟩ | ⟨htr, w₁, ac₁, pcw₁, ps₁⟩
  · have htr₂ : endAddr m₂ a < st.pos + 4 := by rw [rc.endA]; exact htr
    rcases var_tailS p.he₂ p.A₂ a₂.core pc₂ q₂ hkl₂ hv₂ with ⟨-, e₂'⟩ | ⟨h, -⟩
    · exact err_pair p e₁' e₂' hLe
    · exact absurd htr₂ h
  · have htr₂ : ¬endAddr m₂ a < st.pos + 4 := by rw [rc.endA]; exact htr
    rcases var_tailS p.he₂ p.A₂ a₂.core pc₂ q₂ hkl₂ hv₂ with ⟨h, -⟩ | ⟨-, w₂, ac₂, pcw₂, ps₂⟩
    · exact absurd h htr₂
    · rw [hLo] at ac₂
      refine (Two.of_eq ac₁.seg ac₂.seg).rest ?_
      exact next w₁ _ w₂ _ ⟨ac₁.core, ac₂.core, pcw₁, pcw₂, ps₁, ps₂⟩

end

end Ssz.ARM64.ssz_decode_value.Pub.PF
