import SszProofs.RISCV64.ssz_build_proof.PubPre
import SszProofs.RISCV64.ssz_build_proof.PubSp8
import SszProofs.RISCV64.ssz_build_proof.PubLevel3

/-! `ssz_build_proof` public trace on RISC-V: the level induction `LevelsP` (`Pr.levels`, by induction on the
fuel, from the cases `caseEnd`, `caseMixErr`, `caseMixR0`, `caseMixR1`, `preTree*L` and `treeTail`) from the
one callee fact `SubFin`, and the public trace from it (`publicTrace_of_subFin`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (idxBit proofLevels proofData proofSpineRoot walkMixinWord dataRoot)
open EthLib.Serialization.Ssz (lengthWord)
open Ssz.Proofs.Reference.Frame (SlotAgree)

local notation "ofN" => BitVec.ofNat 64

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 100000 in
/-- **The level induction `LevelsP`** from `SubFin`. -/
theorem Pr.levels (hsf : SubFin) (hbig : ¬scr m₁ a < nScr m₁ a) : ∀ P f, LevelsP e₁ e₂ m₁ m₂ a P f := by
  intro P f
  induction f with
  | zero => intro lv w i s used acc₁ acc₂ u₁ u₂ r hr hlev hpos; omega
  | succ f ih =>
    intro lv w i s used acc₁ acc₂ u₁ u₂ r hr hlev hpos hag hl₁ hl₂ h₁ pc₁ h₂ pc₂ lvb
    have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
    have dl := dD_lt m₁ a
    have hU := h₁.usedLe
    rw [proofLevels] at hr
    by_cases ht : dD m₁ a - used = 0
    · rw [if_pos ht] at hr
      subst hr
      exact pr.caseEnd hs₁ h₁ pc₁ h₂ pc₂ ht hl₁ hl₂
    rw [if_neg ht] at hr
    have hu : used < dD m₁ a := by omega
    by_cases hmx' : (refL m₁ a i s).mixin ≠ mixinNone
    · rw [if_pos hmx'] at hr
      have hmx : (refL m₁ a i s).mixin ≠ 0 := hmx'
      by_cases hbit : idxBit (index m₁ a) (dD m₁ a - used - 1) = 1
      · rw [if_pos hbit] at hr
        by_cases hl1 : dD m₁ a - used - 1 ≠ 0
        · rw [if_pos hl1] at hr
          subst hr
          exact pr.caseMixErr hag h₁ pc₁ h₂ pc₂ hu hmx hbit hl1
        · rw [if_neg hl1] at hr
          have hl1' : dD m₁ a - used - 1 = 0 := by omega
          have hP := h₁.p01
          by_cases hP0 : P = 0
          · subst hP0
            subst hr
            exact pr.caseMixR0 hs₁ hag h₁ pc₁ h₂ pc₂ hu hmx hbit hl1' _
          · have hP1 : P = 1 := by omega
            subst hP1
            subst hr
            by_cases hd : (refL m₁ a i s).depth = depthSpine
            · have e1 : dataRoot (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s) =
                  proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) 0 0 := by
                unfold dataRoot proofSpineRoot; rw [if_pos hd]
              rw [e1]
              exact pr.caseMixR1p hbig hag h₁ pc₁ h₂ pc₂ lvb (hl₁ rfl) (hl₂ rfl) hu hmx hbit hl1' hd
            · have e1 : dataRoot (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s) =
                  sibR m₁ a i s 0 (refL m₁ a i s).depth := by
                unfold dataRoot; rw [if_neg hd]
              rw [e1]
              exact pr.caseMixR1 hsf hbig hag h₁ pc₁ h₂ pc₂ lvb (hl₁ rfl) (hl₂ rfl) hu hmx hbit hl1' hd
      · rw [if_neg hbit] at hr
        have hbit0 : bitM m₁ a used = 0 := by unfold bitM idxBit at *; omega
        have hP := h₁.p01
        rw [show dD m₁ a - used - 1 = dD m₁ a - (used + 1) by omega] at hr
        by_cases hP0 : P = 0
        · subst hP0
          obtain ⟨t₁, t₂, A, n, S1, pc₁', pc₂', c₁, c₂, lv1⟩ := pr.preTreeL0L hs₁ hag h₁ pc₁ h₂ pc₂ lvb hu hmx hbit0
          obtain ⟨t₁', t₂', A', n', cs', S2, O₁, O₂⟩ := pr.dataRunP hsf hbig ih hag
            (c₁.any0 (acc' := acc₁ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)])) pc₁'
            (c₂.any0 (acc' := acc₂ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)])) pc₂' lv1
            (fun h1 => absurd h1 (by decide)) (fun h1 => absurd h1 (by decide)) hlev
          subst hr
          exact ⟨t₁', t₂', _, _, _, S1.trans S2, O₁.cons, O₂.cons⟩
        · have hP1 : P = 1 := by omega
          subst hP1
          have hm12 : (refL m₁ a i s).mixin = 1 ∨ (refL m₁ a i s).mixin = 2 := by
            have h2 : (refL m₁ a i s).mixin ≤ 2 := (Ssz.Proofs.Reference.LevelWalk.valueLevel_mixin (descriptorAt m₁ a.type) m₁ i s).1
            omega
          rcases hm12 with hml | hm2
          · obtain ⟨t₁, t₂, A, n, S1, pc₁', pc₂', c₁, c₂, lv1⟩ := pr.preTreeL1L hs₁ hag h₁ pc₁ h₂ pc₂ lvb (hl₁ rfl) (hl₂ rfl)
              hu hmx hml hbit0
            have ew : walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s) = lengthWord (refL m₁ a i s).length := by
              unfold walkMixinWord; rw [if_pos (show (refL m₁ a i s).mixin = mixinLength from hml)]
            obtain ⟨t₁', t₂', A', n', cs', S2, O₁, O₂⟩ := pr.dataRunP hsf hbig ih hag c₁ pc₁' c₂ pc₂' lv1
              (fun _ => by rw [List.length_append, List.length_singleton, hl₁ rfl])
              (fun _ => by rw [List.length_append, List.length_singleton, hl₂ rfl]) hlev
            subst hr
            rw [ew]
            exact ⟨t₁', t₂', _, _, _, S1.trans S2, O₁.cons, O₂.cons⟩
          · obtain ⟨t₁, t₂, A, n, cs, S1, pc₁', pc₂', c₁, c₂, lv1⟩ := pr.preTreeL2L hbig hag h₁ pc₁ h₂ pc₂ lvb (hl₁ rfl) (hl₂ rfl)
              hu hmx hm2 hbit0
            obtain ⟨t₁', t₂', A', n', cs', S2, O₁, O₂⟩ := pr.dataRunP hsf hbig ih hag c₁ pc₁' c₂ pc₂' lv1
              (fun _ => by rw [List.length_append, List.length_singleton, hl₁ rfl])
              (fun _ => by rw [List.length_append, List.length_singleton, hl₂ rfl]) hlev
            subst hr
            exact ⟨t₁', t₂', _, _, _, S1.trans S2, O₁.cons, O₂.cons⟩
    · rw [if_neg hmx'] at hr
      have hmx0 : (refL m₁ a i s).mixin = 0 := by have : (refL m₁ a i s).mixin = mixinNone := not_not.mp hmx'; exact this
      obtain ⟨t₁, t₂, A, n, S1, pc₁', pc₂', c₁, c₂, lv1⟩ := pr.preTree0L hs₁ hag h₁ pc₁ h₂ pc₂ lvb ht hmx0
      obtain ⟨t₁', t₂', A', n', cs', S2, O₁, O₂⟩ := pr.dataRunP hsf hbig ih hag c₁ pc₁' c₂ pc₂' lv1 hl₁ hl₂ hlev
      subst hr
      exact ⟨t₁', t₂', _, _, _, S1.trans S2, O₁, O₂⟩

/-- **The whole run in both runs**, from the level induction. -/
theorem Pr.allH (L : ¬scr m₁ a < nScr m₁ a → ∀ P f, LevelsP e₁ e₂ m₁ m₂ a P f) : ∃ A n cs, DonP e₁ e₂ A n cs := by
  by_cases h0 : index m₁ a = 0
  · exact pr.early0 h0
  by_cases h1 : index m₁ a = 1
  · exact pr.early1 h0 h1
  by_cases hsm : scr m₁ a < nScr m₁ a
  · exact pr.earlySmall h0 h1 hsm
  obtain ⟨u₁, u₂, A0, S0, c₁, c₂⟩ := pr.start h0 h1 hsm
  have hs : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hsm; omega
  obtain ⟨r, hr⟩ : ∃ r, r = passL m₁ a := ⟨_, rfl⟩
  obtain ⟨t₁, t₂, A1, n1, cs1, S1, O1, O2⟩ := pr.pass (L hsm) hsm hr c₁ c₂
  cases r with
  | error c =>
    obtain ⟨-, x₁⟩ := O1
    obtain ⟨-, x₂⟩ := O2
    obtain ⟨f₁, f₂, d₁, d₂⟩ := pr.finishE x₁ x₂
    exact ⟨_, _, _, SegP.done rfl rfl (S0.trans S1) d₁ d₂⟩
  | ok nodes =>
    obtain ⟨pc₁, ⟨lv₁, w₁, i₁, s₁, cr₁⟩, -⟩ := O1
    obtain ⟨pc₂, ⟨lv₂, w₂, i₂, s₂, cr₂⟩, -⟩ := O2
    obtain ⟨v₁, v₂, A2, n2, S2, hs2⟩ := pr.seg0 hs cr₁ pc₁ cr₂ pc₂
    rcases hs2 with ⟨-, -, x₁, x₂⟩ | ⟨-, -, y₁, y₂⟩
    · obtain ⟨f₁, f₂, d₁, d₂⟩ := pr.finishE x₁ x₂
      exact ⟨_, _, _, SegP.done rfl rfl ((S0.trans S1).trans S2) d₁ d₂⟩
    · obtain ⟨t₁', t₂', A3, n3, cs3, S3, O1', O2'⟩ := pr.pass (L hsm) hsm hr y₁ y₂
      obtain ⟨pc₁', ⟨lv₁', w₁', i₁', s₁', cr₁'⟩, -⟩ := O1'
      obtain ⟨pc₂', ⟨lv₂', w₂', i₂', s₂', cr₂'⟩, -⟩ := O2'
      obtain ⟨z₁, z₂, A4, S4, x₁, x₂⟩ := pr.seg1 cr₁' pc₁' cr₂' pc₂'
      obtain ⟨f₁, f₂, d₁, d₂⟩ := pr.finishE x₁ x₂
      exact ⟨_, _, _, SegP.done rfl rfl ((((S0.trans S1).trans S2).trans S3).trans S4) d₁ d₂⟩


end

/-- **`ssz_build_proof` public trace on RISC-V, from `SubFin`** (the callee fact about `ssz_subtree_root`). -/
theorem publicTrace_of_subFin (hsf : SubFin) : spec.PublicTrace machine :=
  publicTrace_of fun {_ _ _ _ _} pr => pr.allH fun hbig => pr.levels hsf hbig

/-- **`ssz_build_proof` public trace on RISC-V.** -/
theorem publicTrace : spec.PublicTrace machine := publicTrace_of_subFin subFin

end Ssz.RISCV64.ssz_build_proof
