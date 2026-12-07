import SszProofs.RISCV64.ssz_build_proof.PubPre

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
open Ssz.Proofs.Reference.BuildProofWalk (treePart proofLevels_unfold)
open Ssz.Reference (idxBit proofLevels)
open Ssz.Proofs.Reference.Frame (SlotAgree)

local notation "ofN" => BitVec.ofNat 64

theorem OutP.cons {e : Env} {m : Bytes} {a : Args} {P : Nat} {acc : List ByteArray} {x : ByteArray}
    {r : Except Nat (List ByteArray)} {t : CPU} (h : OutP e m a P (acc ++ [x]) r t) :
    OutP e m a P acc (r.map (x :: ·)) t := by
  have := OutP.map (pre := [x]) h
  cases r with
  | error c => exact this
  | ok nodes => exact this

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 16000000 in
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
    rw [proofLevels_unfold] at hr
    by_cases ht : dD m₁ a - used = 0
    · rw [if_pos ht] at hr
      subst hr
      exact pr.caseEnd hs₁ h₁ pc₁ h₂ pc₂ ht hl₁ hl₂
    rw [if_neg ht] at hr
    have hu : used < dD m₁ a := by omega
    by_cases hmx : (refL m₁ a i s).mixin ≠ 0
    · rw [if_pos hmx] at hr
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
            exact pr.caseMixR1 hsf hbig hag h₁ pc₁ h₂ pc₂ lvb (hl₁ rfl) (hl₂ rfl) hu hmx hbit hl1'
      · rw [if_neg hbit] at hr
        have hbit0 : bitM m₁ a used = 0 := by unfold bitM idxBit at *; omega
        have hP := h₁.p01
        rw [show dD m₁ a - used - 1 = dD m₁ a - (used + 1) by omega] at hr
        obtain ⟨r', hr'⟩ : ∃ r', r' = treePart (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a)
            (dD m₁ a - (used + 1)) := ⟨_, rfl⟩
        rw [← hr'] at hr
        subst hr
        by_cases hP0 : P = 0
        · subst hP0
          obtain ⟨t₁, t₂, A, n, S1, pc₁', pc₂', c₁, c₂, lv1⟩ := pr.preTreeL0L hs₁ hag h₁ pc₁ h₂ pc₂ lvb hu hmx hbit0
          obtain ⟨t₁', t₂', A', n', cs', S2, O₁, O₂⟩ := pr.treeTail hsf hbig ih hag c₁.any0 pc₁' c₂.any0 pc₂' lv1
            (fun h1 => absurd h1 (by decide)) (fun h1 => absurd h1 (by decide)) hlev hr'
          exact ⟨t₁', t₂', _, _, _, S1.trans S2, O₁.cons, O₂.cons⟩
        · have hP1 : P = 1 := by omega
          subst hP1
          obtain ⟨t₁, t₂, A, n, S1, pc₁', pc₂', c₁, c₂, lv1⟩ := pr.preTreeL1L hs₁ hag h₁ pc₁ h₂ pc₂ lvb (hl₁ rfl) (hl₂ rfl)
            hu hmx hbit0
          obtain ⟨t₁', t₂', A', n', cs', S2, O₁, O₂⟩ := pr.treeTail hsf hbig ih hag c₁ pc₁' c₂ pc₂' lv1
            (fun _ => by rw [List.length_append, List.length_singleton, hl₁ rfl])
            (fun _ => by rw [List.length_append, List.length_singleton, hl₂ rfl]) hlev hr'
          exact ⟨t₁', t₂', _, _, _, S1.trans S2, O₁.cons, O₂.cons⟩
    · rw [if_neg hmx] at hr
      have hmx0 : (refL m₁ a i s).mixin = 0 := by omega
      obtain ⟨t₁, t₂, A, n, S1, pc₁', pc₂', c₁, c₂, lv1⟩ := pr.preTree0L hs₁ hag h₁ pc₁ h₂ pc₂ lvb ht hmx0
      obtain ⟨t₁', t₂', A', n', cs', S2, O₁, O₂⟩ := pr.treeTail hsf hbig ih hag c₁ pc₁' c₂ pc₂' lv1 hl₁ hl₂ hlev hr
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

end Ssz.RISCV64.ssz_build_proof
