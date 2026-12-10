import SszProofs.RISCV64.ssz_build_proof.PubSp6

/-! `ssz_build_proof` public trace, the spine loop against `proofSpine` in two runs (`Pr.spineRun`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (idxBit treeLoop valueLevel proofLevels proofData proofSpine proofTree proofSpineRoot)
open Ssz.Proofs.Reference.Frame (SlotAgree)

local notation "ofN" => BitVec.ofNat 64

theorem OutP.cons {e : Env} {m : Bytes} {a : Args} {P : Nat} {acc : List ByteArray} {x : ByteArray}
    {r : Except Nat (List ByteArray)} {t : CPU} (h : OutP e m a P (acc ++ [x]) r t) :
    OutP e m a P acc (r.map (x :: ·)) t := by
  have := OutP.map (pre := [x]) h
  cases r with
  | error c => exact this
  | ok nodes => exact this

theorem AtSp.anyP {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc acc' : List ByteArray} {k : Nat} {u : CPU} (h : AtSp b e m a 0 lv w i s used acc k u) :
    AtSp b e m a 0 lv w i s used acc' k u := h.any0

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 100000 in
/-- **The spine loop in two runs**, from the head with `r` bits left. -/
theorem Pr.spineRun (hsf : SubFin) (hbig : ¬scr m₁ a < nScr m₁ a) {P f : Nat} (IH : LevelsP e₁ e₂ m₁ m₂ a P f)
    {lv w i : Nat} {s : SlotRef} (hag : SlotAgree m₁ m₂ a.type i s)
    (hlev : levelsOf (descriptorAt m₁ a.type) i ≤ f + 1) :
    ∀ (r used k : Nat) (acc₁ acc₂ : List ByteArray) (u₁ u₂ : CPU), dD m₁ a - used = r → used ≤ dD m₁ a →
      AtSp bound e₁ m₁ a P lv w i s used acc₁ k u₁ → AtSp bound e₂ m₂ a P lv w i s used acc₂ k u₂ → LvB lv u₁ u₂ →
      ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
        OutP e₁ m₁ a P acc₁ (proofSpine (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) r
          (Ssz.Reference.spineLo k) (2 * k)) t₁ ∧
        OutP e₂ m₂ a P acc₂ (proofSpine (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) r
          (Ssz.Reference.spineLo k) (2 * k)) t₂ := by
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  have dl := dD_lt m₁ a
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  intro r
  induction r with
  | zero =>
    intro used k acc₁ acc₂ u₁ u₂ hr hle h₁ h₂ lvb
    rw [proofSpine]
    exact pr.spEndP hs₁ h₁ h₂ hr
  | succ r ih =>
    intro used k acc₁ acc₂ u₁ u₂ hr hle h₁ h₂ lvb
    have hu : used < dD m₁ a := by omega
    rw [proofSpine]
    by_cases hc : (refL m₁ a i s).count ≤ spM k
    · have hc' : (refL m₁ a i s).count ≤ Ssz.Reference.spineLo k := by
        by_cases hk : k ≤ 32
        · rw [← spM_eq hk]; exact hc
        · obtain rfl : k = 33 := by have := h₁.hk; omega
          have := (refL_lt h₁.cr.st).2.2.2.2
          have := spineLo33
          omega
      rw [if_pos hc']
      exact pr.spPastP hag h₁ h₂ hu hc
    · have hlt : spM k < (refL m₁ a i s).count := by omega
      have hk32 := k32_of_lt h₁ hlt
      have hc' : ¬ (refL m₁ a i s).count ≤ Ssz.Reference.spineLo k := by rw [← spM_eq hk32]; exact hc
      rw [if_neg hc']
      have hbm : bitM m₁ a used = idxBit (index m₁ a) r := by unfold bitM; congr 1; omega
      have hrr : dD m₁ a - (used + 1) = r := by omega
      have e2 : 2 * k + 2 = 2 * (k + 1) := by omega
      have hlo := spM_eq hk32
      rcases Nat.lt_or_ge 1 (bitM m₁ a used + 1) with hb1 | hb0
      · -- bit is 1
        have hbit : bitM m₁ a used = 1 := by have := bitM_le m₁ a used; omega
        rw [if_pos (by rw [← hbm]; exact hbit), spine_succ k, e2, ← hlo]
        have hP : P = 0 ∨ P = 1 := by have := h₁.cr.p01; omega
        rcases hP with rfl | rfl
        · obtain ⟨t₁, t₂, A, n, S, A₁, A₂, lv'⟩ := pr.stepR0 hs₁ hag h₁ h₂ hu hlt hbit lvb
          obtain ⟨v₁, v₂, A', n', cs', S', O₁, O₂⟩ := ih (used + 1) (k + 1) (acc₁ ++ [sibR m₁ a i s (spM k) (2 * k)])
            (acc₂ ++ [sibR m₁ a i s (spM k) (2 * k)]) t₁ t₂ (by omega) (by omega) A₁.any0 A₂.any0 lv'
          exact ⟨v₁, v₂, _, _, _, S.trans S', O₁.cons, O₂.cons⟩
        · obtain ⟨t₁, t₂, A, n, cs, S, A₁, A₂, lv'⟩ := pr.stepR1 hsf hbig hag h₁ h₂ hu hlt hbit lvb
          obtain ⟨v₁, v₂, A', n', cs', S', O₁, O₂⟩ := ih (used + 1) (k + 1) _ _ t₁ t₂ (by omega) (by omega) A₁ A₂ lv'
          exact ⟨v₁, v₂, _, _, _, S.trans S', O₁.cons, O₂.cons⟩
      · -- bit is 0
        have hbit : bitM m₁ a used = 0 := by omega
        rw [if_neg (by rw [← hbm]; omega), spine_succ k, e2, ← hlo]
        have hP : P = 0 ∨ P = 1 := by have := h₁.cr.p01; omega
        rcases hP with rfl | rfl
        · obtain ⟨t₁, t₂, A, n, S, T₁, T₂, lv'⟩ := pr.stepL0 hs₁ hag h₁ h₂ hu hlt hbit lvb
            (acc₁' := acc₁ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (Ssz.Reference.spineLo (k + 1)) (2 * (k + 1))])
            (acc₂' := acc₂ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (Ssz.Reference.spineLo (k + 1)) (2 * (k + 1))])
          obtain ⟨v₁, v₂, A', n', cs', S', O₁, O₂⟩ := pr.treeTailG hsf hbig IH hag T₁ T₂ lv' hlev
            (r := proofTree (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) (dD m₁ a - (used + 1)) (spM k) (2 * k)) rfl
          rw [hrr] at O₁ O₂
          exact ⟨v₁, v₂, _, _, _, S.trans S', O₁.cons, O₂.cons⟩
        · by_cases hk' : k < 32
          · obtain ⟨t₁, t₂, A, n, cs, S, T₁, T₂, lv'⟩ := pr.stepL1 hbig hag h₁ h₂ hu hlt hbit hk' lvb
            rw [spM_eq (by omega : k + 1 ≤ 32)] at T₁ T₂
            obtain ⟨v₁, v₂, A', n', cs', S', O₁, O₂⟩ := pr.treeTailG hsf hbig IH hag T₁ T₂ lv' hlev
              (r := proofTree (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) (dD m₁ a - (used + 1)) (spM k) (2 * k)) rfl
            rw [hrr] at O₁ O₂
            exact ⟨v₁, v₂, _, _, _, S.trans S', O₁.cons, O₂.cons⟩
          · obtain rfl : k = 32 := by omega
            obtain ⟨t₁, t₂, A, n, S, T₁, T₂, lv'⟩ := pr.stepL1z hs₁ hag h₁ h₂ hu hlt hbit lvb
            have hz : proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (Ssz.Reference.spineLo (32 + 1)) (2 * (32 + 1)) =
                Ssz.Reference.zeroNode := by
              unfold proofSpineRoot Ssz.Reference.spineWith
              have h33 : 2 ^ 64 ≤ Ssz.Reference.spineLo (32 + 1) := spineLo33
              rw [if_pos (by have := (refL_lt h₁.cr.st).2.2.2.2; omega)]
            rw [hz]
            obtain ⟨v₁, v₂, A', n', cs', S', O₁, O₂⟩ := pr.treeTailG hsf hbig IH hag T₁ T₂ lv' hlev
              (r := proofTree (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) (dD m₁ a - (used + 1)) (spM 32) (2 * 32)) rfl
            rw [hrr] at O₁ O₂
            exact ⟨v₁, v₂, _, _, _, S.trans S', O₁.cons, O₂.cons⟩

end

end Ssz.RISCV64.ssz_build_proof
