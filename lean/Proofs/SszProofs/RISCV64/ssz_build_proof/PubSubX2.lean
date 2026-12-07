import SszProofs.RISCV64.ssz_build_proof.PubSubX1

/-! `ssz_build_proof` public trace on RISC-V: the `Level` bytes at the exit of `ssz_subtree_root`, the
two-run part. `leafTwoLv` is `leafTwoNw` that also gives `LvEqNw` at the loop end; `closeLoopLx` and
`tailLx` carry the first 80 bytes of `level` from the loop end to the end state; `key_exitLx` is
`key_twoNw` with `LvEqNw` at the end state. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop closeRun)
open Ssz.RISCV64 (routineBase Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.Frame (AgreeOn)

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- **The leaf loop in the two runs**, with the `level` bytes equal at its end. -/
theorem leafTwoLv (P : PCNw b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) (eqL₁ : LeafEq b m₁ a) (eqL₂ : LeafEq b m₂ a)
    (pubL : PubLeafNw b m₁ a) {r0₁ r0₂ : Frontier × ByteArray} :
    ∀ n k u₁ u₂, mm m₁ a - k = n → AtL b e₁ m₁ a r0₁ k u₁ → AtL b e₂ m₂ a r0₂ k u₂ → LvEqNw a u₁ u₂ →
      ∃ v₁ v₂, TwoNw e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtL b e₁ m₁ a r0₁ (mm m₁ a) v₁ ∧ AtL b e₂ m₂ a r0₂ (mm m₂ a) v₂ ∧
        LvEqNw a v₁ v₂ := by
  intro n
  induction n with
  | zero =>
    intro k u₁ u₂ hn h₁ h₂ lv
    have hk : k = mm m₁ a := by have := h₁.hk; omega
    subst hk
    exact ⟨u₁, u₂, TwoNw.refl h₁.mem.auth h₂.mem.auth, h₁, by rw [P.mm_eqNw]; exact h₂, lv⟩
  | succ n ih =>
    intro k u₁ u₂ hn h₁ h₂ lv
    obtain ⟨v₁, v₂, T, h₁', h₂', lv'⟩ := turnTwoNw P hlt eqL₁ eqL₂ pubL h₁ h₂ lv (by omega)
    obtain ⟨w₁, w₂, T', L₁, L₂, lw⟩ := ih (k + 1) v₁ v₂ (by omega) h₁' h₂' lv'
    exact ⟨w₁, w₂, T.trans T', L₁, L₂, lw⟩

end

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- **One closing step**, with the `level` bytes kept. -/
theorem closeStepLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {p : Bool} {u : CPU} (h : AtC b e m a F1 c0 j p u)
    (hj : j < dp m a) :
    ∃ (v : CPU) (p' : Bool) (A : List Access) (n : Nat) (cs : List String),
      Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ AtC b e m a F1 c0 (j + 1) p' v ∧
      ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  have h2 : mm m a / 2 ^ j % 2 = 0 ∨ mm m a / 2 ^ j % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  cases p with
  | true =>
    rcases h2 with h2 | h2
    · obtain ⟨v, A, n, cs, g, H, l⟩ := closeCTLx ent adm hb hlt h hj h2
      exact ⟨v, true, A, n, cs, g, H, l⟩
    · obtain ⟨v, A, n, cs, g, H, l⟩ := closeBTLx ent adm hb hlt h hj h2
      exact ⟨v, true, A, n, cs, g, H, l⟩
  | false =>
    rcases h2 with h2 | h2
    · obtain ⟨v, A, g, -, H, l⟩ := closeDLx ent adm (by omega) h hj h2
      exact ⟨v, false, A, _, _, g, H, l⟩
    · obtain ⟨v, A, n, cs, g, H, l⟩ := closeATLx ent adm hb hlt h hj h2
      exact ⟨v, true, A, n, cs, g, H, l⟩

/-- **The closing loop**, with the `level` bytes kept. -/
theorem closeLoopLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} :
    ∀ n j p u, dp m a - j = n → AtC b e m a F1 c0 j p u →
      ∃ (v : CPU) (p' : Bool) (A : List Access) (n' : Nat) (cs : List String),
        Seg e.base e.cpu.mem u 0 v 0 A n' cs ∧ AtC b e m a F1 c0 (dp m a) p' v ∧
        ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  intro n
  induction n with
  | zero =>
    intro j p u hn h
    have hj : j = dp m a := by have := h.hj; omega
    subst hj
    exact ⟨u, p, [], 0, [], Seg.refl 0 h.mem.auth, h, fun _ _ => rfl⟩
  | succ n ih =>
    intro j p u hn h
    obtain ⟨v, p', A, n', cs, g, H, l⟩ := closeStepLx ent adm hb hlt h (by omega)
    obtain ⟨w, p'', A2, n2, cs2, g2, H2, l2⟩ := ih (j + 1) p' v (by omega) H
    exact ⟨w, p'', _, _, _, g.trans g2, H2, fun i hi => by rw [l2 i hi, l i hi]⟩

/-- **From the end of the leaf loop to the end state**, with the `level` bytes kept. -/
theorem tailLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a) {u1 u2 : CPU}
    (h2 : AtL b e m a (leafLoop (leafF m a) (lo m a) (mm m a) 0 (Fm m a u1.mem) (Hm m a u1.mem)) (mm m a) u2) :
    ∃ (w : CPU) (A : List Access) (n : Nat) (cs : List String),
      Seg e.base e.cpu.mem u2 0 w 0 A n cs ∧ AtFin b e m a w ∧
      ∀ i < 80, w.mem.read8 (addr (a.level + i)) = u2.mem.read8 (addr (a.level + i)) := by
  obtain ⟨u3, A3, g3, -, h3, l3⟩ := exitLoopLx ent adm (by omega) hlt h2
  obtain ⟨u4, p, A4, n4, cs4, g4, h4, l4⟩ := closeLoopLx ent adm hb hlt (dp m a) 0 false u3 (by omega) h3
  obtain ⟨u5, A5, n5, g5, -, -, e5, r5, l5⟩ := pathEndLx ent adm (by omega) h4
  exact ⟨u5, _, _, _, g3.trans (g4.trans g5), fin_ofNw hlt h2 h4 e5 r5, fun i hi => by
    rw [l5 i hi, l4 i hi, l3 i hi]⟩

end

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- **The two runs from the entry to the end state**, with the `level` bytes equal there. -/
theorem key_exitLx (P : PCNw b e₁ e₂ m₁ m₂ a) (eqL₁ : LeafEq b m₁ a) (eqL₂ : LeafEq b m₂ a) (pubL : PubLeafNw b m₁ a) :
    ∃ u₁ u₂, (∃ A n cs, Seg e₁.base e₁.cpu.mem e₁.cpu 0 u₁ 0 A n cs) ∧
      (∃ A n cs, Seg e₂.base e₂.cpu.mem e₂.cpu 0 u₂ 0 A n cs) ∧ AtFin b e₁ m₁ a u₁ ∧ AtFin b e₂ m₂ a u₂ ∧
      LvEqNw a u₁ u₂ := by
  have hb := P.hb
  have lvE : ∀ i < 80, m₁ (addr (a.level + i)) = m₂ (addr (a.level + i)) := by
    intro i hi
    have lF := (facts P.ent₁ P.adm₁).lF
    exact P.ag _ (Or.inr (Or.inr (Or.inr (Or.inl (Ssz.Proofs.Reference.Frame.within_addr _ _ _ hi (by omega))))))
  obtain ⟨s₁, g0₁, st₁⟩ := (pre_x P.ent₁ P.adm₁ (by omega)).1 P.adm₁.placed e₁.cpu (st0 P.ent₁ P.adm₁)
  obtain ⟨s₂, g0₂, st₂⟩ := (pre_x P.ent₂ P.adm₂ (by omega)).1 P.adm₂.placed e₂.cpu (st0 P.ent₂ P.adm₂)
  by_cases hle : cnt m₁ a ≤ lo m₁ a
  · have hle₂ : cnt m₂ a ≤ lo m₂ a := by rw [P.cnt_eqNw, P.lo_eqNw]; exact hle
    obtain ⟨u₁, A₁, g₁, -, f₁, l₁⟩ := pathZeroLx P.ent₁ P.adm₁ (by omega) hle st₁
    obtain ⟨u₂, A₂, g₂, -, f₂, l₂⟩ := pathZeroLx P.ent₂ P.adm₂ (by omega) hle₂ st₂
    exact ⟨u₁, u₂, ⟨_, _, _, g0₁.trans g₁⟩, ⟨_, _, _, g0₂.trans g₂⟩, f₁, f₂, fun i hi => by
      rw [l₁ i hi, l₂ i hi]; exact lvE i hi⟩
  · have hlt : lo m₁ a < cnt m₁ a := by omega
    have hlt₂ := lo_lt₂Nw P hlt
    obtain ⟨u1₁, g1₁, -, -, h1₁, lv1₁⟩ := pathSetupT_x P.ent₁ P.adm₁ (by omega) hlt st₁
    obtain ⟨u1₂, g1₂, -, -, h1₂, lv1₂⟩ := pathSetupT_x P.ent₂ P.adm₂ (by omega) hlt₂ st₂
    have lv1 : LvEqNw a u1₁ u1₂ := by
      intro i hi
      rw [lv1₁ i hi, lv1₂ i hi]
      exact lvE i hi
    obtain ⟨u2₁, u2₂, ⟨AL, nL, csL, gL₁, gL₂⟩, h2₁, h2₂, lv2⟩ :=
      leafTwoLv P hlt eqL₁ eqL₂ pubL (mm m₁ a) 0 u1₁ u1₂ (by omega) h1₁ h1₂ lv1
    obtain ⟨w₁, A₁, n₁, cs₁, gT₁, f₁, l₁⟩ := tailLx P.ent₁ P.adm₁ P.hb hlt h2₁
    obtain ⟨w₂, A₂, n₂, cs₂, gT₂, f₂, l₂⟩ := tailLx P.ent₂ P.adm₂ P.hb hlt₂ h2₂
    exact ⟨w₁, w₂, ⟨_, _, _, (g0₁.trans g1₁).trans (gL₁.trans gT₁)⟩, ⟨_, _, _, (g0₂.trans g1₂).trans (gL₂.trans gT₂)⟩,
      f₁, f₂, fun i hi => by rw [l₁ i hi, l₂ i hi]; exact lv2 i hi⟩

end

end Ssz.RISCV64.ssz_subtree_root
