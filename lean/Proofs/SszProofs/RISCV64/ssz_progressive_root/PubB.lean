import SszProofs.RISCV64.ssz_progressive_root.PubAcc

/-! `ssz_progressive_root` two-run frame: `Pr` (two segments with the same accesses), `Two` (two
admissible entries with the same base and `sp`, memories agreeing on `RdP`), and the first loop in
both runs (`search2`). -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (SearchInv SearchGo spineLast spineLo)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.Proofs.Reference.Frame (levelAt_same sameBytes_of_agree u64At_same)

/-- Two segments with the same accesses, step count and calls. -/
def Pr (e₁ e₂ : Env) (u₁ u₂ v₁ v₂ : CPU) (n : Nat) (cs : List String) : Prop :=
  ∃ A, Seg e₁.base e₁.cpu.mem u₁ 0 v₁ 0 A n cs ∧ Seg e₂.base e₂.cpu.mem u₂ 0 v₂ 0 A n cs

theorem Pr.trans {e₁ e₂ : Env} {u₁ u₂ v₁ v₂ w₁ w₂ : CPU} {n n' : Nat} {cs cs' : List String}
    (h : Pr e₁ e₂ u₁ u₂ v₁ v₂ n cs) (h' : Pr e₁ e₂ v₁ v₂ w₁ w₂ n' cs') :
    Pr e₁ e₂ u₁ u₂ w₁ w₂ (n + n') (cs ++ cs') := by
  obtain ⟨A, g₁, g₂⟩ := h
  obtain ⟨A', g₁', g₂'⟩ := h'
  exact ⟨A ++ A', g₁.trans g₁', g₂.trans g₂'⟩

theorem Pr.mk' {e₁ e₂ : Env} {u₁ u₂ v₁ v₂ : CPU} {A₁ A₂ : List Access} {n₁ n₂ : Nat} {cs₁ cs₂ : List String}
    (g₁ : Seg e₁.base e₁.cpu.mem u₁ 0 v₁ 0 A₁ n₁ cs₁) (g₂ : Seg e₂.base e₂.cpu.mem u₂ 0 v₂ 0 A₂ n₂ cs₂)
    (hA : A₁ = A₂) (hn : n₁ = n₂) (hc : cs₁ = cs₂) : Pr e₁ e₂ u₁ u₂ v₁ v₂ n₁ cs₁ := by
  subst hA hn hc; exact ⟨_, g₁, g₂⟩

theorem Pr.cast {e₁ e₂ : Env} {u₁ u₂ v₁ v₂ : CPU} {n n' : Nat} {cs : List String}
    (h : Pr e₁ e₂ u₁ u₂ v₁ v₂ n cs) (hn : n = n') : Pr e₁ e₂ u₁ u₂ v₁ v₂ n' cs := hn ▸ h

/-- The two-run frame. -/
structure Two (b : Nat) (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  ent₁ : entry m₁ a
  ent₂ : entry m₂ a
  adm₁ : Adm b e₁ m₁ a
  adm₂ : Adm b e₂ m₂ a
  hB : e₁.base = e₂.base
  hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2
  ag : ∀ p, RdP m₁ a p → m₁ p = m₂ p

namespace Two

variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (T : Two b e₁ e₂ m₁ m₂ a)
include T

theorem level80 : SameBytes m₁ m₂ a.level 80 :=
  sameBytes_of_agree (fun p hp => (T.ag p (Or.inr (Or.inl hp))).symm)
    (by have := T.ent₁.2.2.2.1; unfold Fits levelSize at this; omega)

theorem range16 : SameBytes m₁ m₂ a.range 16 :=
  sameBytes_of_agree (fun p hp => (T.ag p (Or.inr (Or.inr (Or.inl hp)))).symm)
    (by have := T.ent₁.2.2.2.2.2.1; unfold Fits at this; omega)

theorem L : L m₂ a = L m₁ a := levelAt_same T.level80

theorem cnt : cnt m₂ a = cnt m₁ a := by show (Ssz.Contract.ProgressiveRoot.L m₂ a).count = _; rw [T.L]

theorem lo : lo m₂ a = lo m₁ a := by
  show Ssz.Layout.rangeLo m₂ a.range = _
  unfold Ssz.Layout.rangeLo
  exact u64At_same (fun i hi => T.range16 i (by omega))

theorem dp : dp m₂ a = dp m₁ a := by
  show Ssz.Layout.rangeDepth m₂ a.range = _
  unfold Ssz.Layout.rangeDepth
  exact u64At_same (fun i hi => by rw [Nat.add_assoc]; exact T.range16 (8 + i) (by omega))

end Two

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem searchGoX (ent : entry m₁ a) (adm : Adm b e₁ m₁ a) {lo d k : Nat} {u : CPU}
    (h : AtS b e₁ m₁ a lo d k u) (hg : SearchGo (cnt m₁ a) lo d) :
    ∃ v, Seg e₁.base e₁.cpu.mem u 0 v 0 (searchIter_x_A (e := e₁)) 9 [] ∧ AtS b e₁ m₁ a (lo + 2 ^ d) (d + 2) (k + 1) v ∧ v.mem = u.mem := by
  obtain ⟨v, g, pc, regs, r5, s3, s4, hm⟩ := runS adm h (searchIter_x ent adm h.inv hg)
  exact ⟨v, g, ⟨⟨pc, regs, s3, s4, r5, by rw [hm]; exact h.mem, Ssz.Reference.search_step_inv h.inv hg⟩, hm⟩⟩

theorem stopLtX (ent : entry m₁ a) (adm : Adm b e₁ m₁ a) {lo d k : Nat} {u : CPU}
    (h : AtS b e₁ m₁ a lo d k u) (hng : ¬ SearchGo (cnt m₁ a) lo d) (h64 : d < 64) :
    ∃ v, Seg e₁.base e₁.cpu.mem u 0 v 0 (stopLt_x_A (e := e₁)) 6 [] ∧ AtE b e₁ m₁ a lo d k v ∧ v.mem = u.mem := by
  obtain ⟨v, g, pc, regs, -, s3, s4, hm⟩ := runS adm h (stopLt_x ent adm h.inv hng h64)
  exact ⟨v, g, ⟨pc, regs, s3, s4, by rw [hm]; exact h.mem, h.inv, hng⟩, hm⟩

theorem stopGeX (ent : entry m₁ a) (adm : Adm b e₁ m₁ a) {lo d k : Nat} {u : CPU}
    (h : AtS b e₁ m₁ a lo d k u) (hng : ¬ SearchGo (cnt m₁ a) lo d) (h64 : ¬ d < 64) :
    ∃ v, Seg e₁.base e₁.cpu.mem u 0 v 0 (stopGe_x_A (e := e₁)) 2 [] ∧ AtE b e₁ m₁ a lo d k v ∧ v.mem = u.mem := by
  obtain ⟨v, g, pc, regs, -, s3, s4, hm⟩ := runS adm h (stopGe_x ent adm h.inv h64)
  exact ⟨v, g, ⟨pc, regs, s3, s4, by rw [hm]; exact h.mem, h.inv, hng⟩, hm⟩

/-- **The first loop in both runs.** -/
theorem search2 (T : Two b e₁ e₂ m₁ m₂ a) :
    ∀ n lo d k u₁ u₂, 32 - k ≤ n → AtS b e₁ m₁ a lo d k u₁ → AtS b e₂ m₂ a lo d k u₂ →
      ∃ v₁ v₂ k' s, Pr e₁ e₂ u₁ u₂ v₁ v₂ s [] ∧
        AtE b e₁ m₁ a (spineLast (cnt m₁ a) lo d).1 (spineLast (cnt m₁ a) lo d).2 k' v₁ ∧
        AtE b e₂ m₂ a (spineLast (cnt m₁ a) lo d).1 (spineLast (cnt m₁ a) lo d).2 k' v₂ ∧
        v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem := by
  have hc := T.cnt
  have A1 : searchIter_x_A (e := e₂) = searchIter_x_A (e := e₁) := by simp only [searchIter_x_A, T.hB]
  have A2 : stopLt_x_A (e := e₂) = stopLt_x_A (e := e₁) := by simp only [stopLt_x_A, T.hB]
  have A3 : stopGe_x_A (e := e₂) = stopGe_x_A (e := e₁) := by simp only [stopGe_x_A, T.hB]
  have stop : ∀ lo d k u₁ u₂, AtS b e₁ m₁ a lo d k u₁ → AtS b e₂ m₂ a lo d k u₂ → ¬ SearchGo (cnt m₁ a) lo d →
      ∃ v₁ v₂ s, Pr e₁ e₂ u₁ u₂ v₁ v₂ s [] ∧ AtE b e₁ m₁ a lo d k v₁ ∧ AtE b e₂ m₂ a lo d k v₂ ∧
        v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem := by
    intro lo d k u₁ u₂ h₁ h₂ hng
    have hng₂ : ¬ SearchGo (cnt m₂ a) lo d := by rw [hc]; exact hng
    by_cases h64 : d < 64
    · obtain ⟨v₁, g₁, a₁, k₁⟩ := stopLtX T.ent₁ T.adm₁ h₁ hng h64
      obtain ⟨v₂, g₂, a₂, k₂⟩ := stopLtX T.ent₂ T.adm₂ h₂ hng₂ h64
      rw [A2] at g₂
      exact ⟨v₁, v₂, 6, ⟨_, g₁, g₂⟩, a₁, a₂, k₁, k₂⟩
    · obtain ⟨v₁, g₁, a₁, k₁⟩ := stopGeX T.ent₁ T.adm₁ h₁ hng h64
      obtain ⟨v₂, g₂, a₂, k₂⟩ := stopGeX T.ent₂ T.adm₂ h₂ hng₂ h64
      rw [A3] at g₂
      exact ⟨v₁, v₂, 2, ⟨_, g₁, g₂⟩, a₁, a₂, k₁, k₂⟩
  intro n
  induction n with
  | zero =>
    intro lo d k u₁ u₂ hn h₁ h₂
    by_cases hg : SearchGo (cnt m₁ a) lo d
    · exfalso
      have nw := Ssz.Reference.search_step_nowrap (cnt_lt T.ent₁ T.adm₁) (by have := h₁.inv.1; omega) hg
      have hi' := Ssz.Reference.search_step_inv h₁.inv hg
      have := Ssz.Reference.level_le_32 (cnt_lt T.ent₁ T.adm₁)
        (show spineLo (k + 1) < cnt m₁ a by rw [← hi'.2.1]; exact hi'.2.2)
      omega
    · obtain ⟨v₁, v₂, s, g, a₁, a₂, k₁, k₂⟩ := stop lo d k u₁ u₂ h₁ h₂ hg
      refine ⟨v₁, v₂, k, s, g, ?_, ?_, k₁, k₂⟩ <;> (unfold SearchGo at hg; rw [spineLast, dif_neg hg]) <;> assumption
  | succ n ih =>
    intro lo d k u₁ u₂ hn h₁ h₂
    by_cases hg : SearchGo (cnt m₁ a) lo d
    · have hg₂ : SearchGo (cnt m₂ a) lo d := by rw [hc]; exact hg
      obtain ⟨v₁, g₁, a₁, k₁⟩ := searchGoX T.ent₁ T.adm₁ h₁ hg
      obtain ⟨v₂, g₂, a₂, k₂⟩ := searchGoX T.ent₂ T.adm₂ h₂ hg₂
      rw [A1] at g₂
      obtain ⟨w₁, w₂, k', s2, g, b₁, b₂, c₁, c₂⟩ := ih (lo + 2 ^ d) (d + 2) (k + 1) v₁ v₂ (by
        have hi' := Ssz.Reference.search_step_inv h₁.inv hg
        have := Ssz.Reference.level_le_32 (cnt_lt T.ent₁ T.adm₁)
          (show spineLo (k + 1) < cnt m₁ a by rw [← hi'.2.1]; exact hi'.2.2)
        omega) a₁ a₂
      refine ⟨w₁, w₂, k', 9 + s2, (Pr.trans ⟨_, g₁, g₂⟩ g).cast rfl, ?_, ?_, by rw [c₁, k₁], by rw [c₂, k₂]⟩ <;>
        (have hg' := hg; unfold SearchGo at hg'; rw [spineLast, dif_pos hg']) <;> assumption
    · obtain ⟨v₁, v₂, s, g, a₁, a₂, k₁, k₂⟩ := stop lo d k u₁ u₂ h₁ h₂ hg
      refine ⟨v₁, v₂, k, s, g, ?_, ?_, k₁, k₂⟩ <;> (unfold SearchGo at hg; rw [spineLast, dif_neg hg]) <;> assumption

end

end Ssz.RISCV64.ssz_progressive_root
