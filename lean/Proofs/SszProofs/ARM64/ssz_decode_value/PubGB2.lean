import SszProofs.ARM64.ssz_decode_value.PubGB1

/-!
Public trace, group G: `pathGP_of`, the label 288 piece for two runs, from the reference agreement
(`RefAgreeP`) and the tail (`TailOkN`, proved in PubGB0 as `tail_ok_n`).

`pathGP : RefAgreeP → PathGP`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue
open Ssz.Reference (DState decStep decFinish)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The step of the second run from the first, by the agreement of the verdicts. -/
theorem step_of_agree {m₁ m₂ : Bytes} {a : Args} (ra : RefAgree m₁ m₂ a) {st : DState}
    (hstep : decStep (D m₁ a) m₁ (kid m₁ a) (endAddr m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (scope m₁ a)
      (st0 m₁ a) = decFinish (slotRef m₁ a) (.ok st)) :
    decStep (D m₂ a) m₂ (kid m₂ a) (endAddr m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (scope m₂ a) (st0 m₂ a) =
      decFinish (slotRef m₂ a) (.ok st) := by
  rw [← wv_eq, ra.verdict, wv_eq, hstep, ra.slot]

theorem pathGP_of (T : TailOkN) (R : RefAgreeP) : PathGP := by
  intro e₁ e₂ m₁ m₂ a pr u₁ evs₁ u₂ evs₂ st hstep h₁ h₂
  have ra := R pr
  have hstep₂ := step_of_agree ra hstep
  obtain ⟨v₁, s₁, D₁⟩ := g288_run pr.he₁ pr.A₁ h₁.core h₁.pc hstep h₁.cur
  obtain ⟨v₂, s₂, D₂⟩ := g288_run pr.he₂ pr.A₂ h₂.core h₂.pc hstep₂ h₂.cur
  have hS : S0 e₂.state = S0 e₁.state := by unfold S0; rw [pr.sp]
  have hT : (T0 e₂).sp = (T0 e₁).sp := by rw [sp_T0, sp_T0, hS]
  have hL : g288Ev e₂.base (T0 e₂).sp (S0 e₂.state) a.ctx a.cursor (slotRef m₂ a).p
        (decide ((slotRef m₂ a).form = Ssz.Layout.formNested)) (writes m₂ a) =
      g288Ev e₁.base (T0 e₁).sp (S0 e₁.state) a.ctx a.cursor (slotRef m₁ a).p
        (decide ((slotRef m₁ a).form = Ssz.Layout.formNested)) (writes m₁ a) := by
    rw [pr.base, hT, hS, ra.slot, ra.writes]
  have hSt : g288St m₂ a st = g288St m₁ a st := by unfold g288St; rw [ra.slot]
  rw [hL] at s₂ D₂
  rw [hSt] at D₂
  exact (Two.of_eq s₁ s₂).rest (T e₁ e₂ m₁ m₂ a pr v₁ _ v₂ _ _ D₁ D₂)

/-- **Piece G.** -/
theorem pathGP (R : RefAgreeP) : PathGP := pathGP_of tail_ok_n R

end Ssz.ARM64.ssz_decode_value.Pub
