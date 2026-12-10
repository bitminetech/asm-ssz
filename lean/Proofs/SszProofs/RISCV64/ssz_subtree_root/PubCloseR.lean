import SszProofs.RISCV64.ssz_subtree_root.PubLoopR

/-! The closing loop of `ssz_subtree_root` in the two runs: one step (`closeStepTwo`, four
cases on the bit of `m` and the pending flag, which are the same in the two runs) and the
loop (`closeTwo`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Layout
open Ssz.Reference (Frontier)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes)

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- **One closing step in the two runs.** -/
theorem closeStepTwo (P : PC b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) {F1₁ F1₂ : Frontier}
    {c0₁ c0₂ : Bool × ByteArray} {j : Nat} {p : Bool} {u₁ u₂ : CPU}
    (h₁ : AtC b e₁ m₁ a F1₁ c0₁ j p u₁) (h₂ : AtC b e₂ m₂ a F1₂ c0₂ j p u₂) (hj : j < dp m₁ a)
    (lv : LvEq a u₁ u₂) :
    ∃ v₁ v₂ p', Two e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtC b e₁ m₁ a F1₁ c0₁ (j + 1) p' v₁ ∧ AtC b e₂ m₂ a F1₂ c0₂ (j + 1) p' v₂ ∧
      LvEq a v₁ v₂ := by
  have hlt₂ := lo_lt₂ P hlt
  have hj₂ : j < dp m₂ a := by rw [P.dp_eq]; exact hj
  have em : mm m₂ a = mm m₁ a := P.mm_eq
  have h2 : mm m₁ a / 2 ^ j % 2 = 0 ∨ mm m₁ a / 2 ^ j % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  cases p with
  | true =>
    rcases h2 with h2 | h2
    · obtain ⟨s₁, o₁, v₁, c₁, t₁, cb₁, csp₁, ad₁, en₁, sh₁, ru₁, pc₁, g₁, cg₁, f₁, H₁, L₁⟩ :=
        closeCT_x P.ent₁ P.adm₁ P.hb hlt h₁ hj h2
      obtain ⟨s₂, o₂, v₂, c₂, t₂, cb₂, csp₂, ad₂, en₂, sh₂, ru₂, pc₂, g₂, cg₂, f₂, H₂, L₂⟩ :=
        closeCT_x P.ent₂ P.adm₂ P.hb hlt₂ h₂ hj₂ (by rw [em]; exact h2)
      simp only [P.hargs_eq, P.zero_eq, P.hN_eq] at ad₂ en₂ sh₂
      exact ⟨v₁, v₂, true, three P g₁ cg₁ f₁ g₂ cg₂ f₂
        (by simp only [closeCT_x_A1, sp1, ← P.hB, ← P.hSP, P.zero_eq, P.hN_eq, P.dp_eq])
        (by simp only [closeCT_x_A2, closeTail_x_A, closeJump_x_A, sp1, ← P.hB, ← P.hSP, P.zero_eq, P.hN_eq, P.dp_eq])
        (by rw [pc₁, pc₂, P.hB]) cb₁ cb₂ csp₁ csp₂ ad₁ ad₂ en₁ en₂ sh₁ sh₂ ru₁ ru₂, H₁, H₂,
        fun i hi => by rw [L₁ i hi, L₂ i hi]; exact lv i hi⟩
    · obtain ⟨s₁, o₁, v₁, c₁, t₁, cb₁, csp₁, ad₁, en₁, sh₁, ru₁, pc₁, g₁, cg₁, f₁, H₁, L₁⟩ :=
        closeBT_x P.ent₁ P.adm₁ P.hb hlt h₁ hj h2
      obtain ⟨s₂, o₂, v₂, c₂, t₂, cb₂, csp₂, ad₂, en₂, sh₂, ru₂, pc₂, g₂, cg₂, f₂, H₂, L₂⟩ :=
        closeBT_x P.ent₂ P.adm₂ P.hb hlt₂ h₂ hj₂ (by rw [em]; exact h2)
      simp only [P.hargs_eq, P.zero_eq, P.hN_eq] at ad₂ en₂ sh₂
      exact ⟨v₁, v₂, true, three P g₁ cg₁ f₁ g₂ cg₂ f₂
        (by simp only [closeBT_x_A1, sp1, ← P.hB, ← P.hSP, P.zero_eq, P.hN_eq, P.dp_eq])
        (by simp only [closeBT_x_A2, closeTail_x_A, closeJump_x_A, sp1, ← P.hB, ← P.hSP, P.zero_eq, P.hN_eq, P.dp_eq])
        (by rw [pc₁, pc₂, P.hB]) cb₁ cb₂ csp₁ csp₂ ad₁ ad₂ en₁ en₂ sh₁ sh₂ ru₁ ru₂, H₁, H₂,
        fun i hi => by rw [L₁ i hi, L₂ i hi]; exact lv i hi⟩
  | false =>
    rcases h2 with h2 | h2
    · obtain ⟨v₁, g₁, -, H₁, M₁⟩ := closeD_x P.ent₁ P.adm₁ (by have := P.hb; omega) h₁ hj h2
      obtain ⟨v₂, g₂, -, H₂, M₂⟩ := closeD_x P.ent₂ P.adm₂ (by have := P.hb; omega) h₂ hj₂ (by rw [em]; exact h2)
      exact ⟨v₁, v₂, false, Two.of g₁ g₂ (by simp only [closeD_x_A, closeTail_x_A, sp1, ← P.hB, ← P.hSP]) rfl, H₁, H₂,
      fun i hi => by rw [M₁, M₂]; exact lv i hi⟩
    · obtain ⟨s₁, o₁, v₁, c₁, t₁, cb₁, csp₁, ad₁, en₁, sh₁, ru₁, pc₁, g₁, cg₁, f₁, H₁, L₁⟩ :=
        closeAT_x P.ent₁ P.adm₁ P.hb hlt h₁ hj h2
      obtain ⟨s₂, o₂, v₂, c₂, t₂, cb₂, csp₂, ad₂, en₂, sh₂, ru₂, pc₂, g₂, cg₂, f₂, H₂, L₂⟩ :=
        closeAT_x P.ent₂ P.adm₂ P.hb hlt₂ h₂ hj₂ (by rw [em]; exact h2)
      simp only [P.hargs_eq, P.zero_eq, P.hN_eq] at ad₂ en₂ sh₂
      exact ⟨v₁, v₂, true, three P g₁ cg₁ f₁ g₂ cg₂ f₂
        (by simp only [closeAT_x_A1, sp1, ← P.hB, ← P.hSP, P.zero_eq, P.hN_eq, P.dp_eq])
        (by simp only [closeAT_x_A2, closeTail_x_A, closeJump_x_A, sp1, ← P.hB, ← P.hSP, P.zero_eq, P.hN_eq, P.dp_eq])
        (by rw [pc₁, pc₂, P.hB]) cb₁ cb₂ csp₁ csp₂ ad₁ ad₂ en₁ en₂ sh₁ sh₂ ru₁ ru₂, H₁, H₂,
        fun i hi => by rw [L₁ i hi, L₂ i hi]; exact lv i hi⟩

/-- **The closing loop in the two runs.** -/
theorem closeTwo (P : PC b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) {F1₁ F1₂ : Frontier}
    {c0₁ c0₂ : Bool × ByteArray} :
    ∀ n j p u₁ u₂, dp m₁ a - j = n → AtC b e₁ m₁ a F1₁ c0₁ j p u₁ → AtC b e₂ m₂ a F1₂ c0₂ j p u₂ →
      LvEq a u₁ u₂ →
      ∃ v₁ v₂ p', Two e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtC b e₁ m₁ a F1₁ c0₁ (dp m₁ a) p' v₁ ∧
        AtC b e₂ m₂ a F1₂ c0₂ (dp m₂ a) p' v₂ ∧ LvEq a v₁ v₂ := by
  intro n
  induction n with
  | zero =>
    intro j p u₁ u₂ hn h₁ h₂ lv
    have hj : j = dp m₁ a := by have := h₁.hj; omega
    subst hj
    exact ⟨u₁, u₂, p, Two.refl h₁.mem.auth h₂.mem.auth, h₁, by rw [P.dp_eq]; exact h₂, lv⟩
  | succ n ih =>
    intro j p u₁ u₂ hn h₁ h₂ lv
    obtain ⟨v₁, v₂, p', T, h₁', h₂', lv'⟩ := closeStepTwo P hlt h₁ h₂ (by omega) lv
    obtain ⟨w₁, w₂, p'', T', L₁, L₂, lw⟩ := ih (j + 1) p' v₁ v₂ (by omega) h₁' h₂' lv'
    exact ⟨w₁, w₂, p'', T.trans T', L₁, L₂, lw⟩

end

end Ssz.RISCV64.ssz_subtree_root
