import SszProofs.ARM64.ssz_subtree_root.PubFinX
import SszProofs.ARM64.ssz_subtree_root.PubClose0

/-!
The closing loop of `ssz_subtree_root` in both runs: one turn (`close_turn_two`) and all
turns (`close_loop_two`), with the same counter and pending flag in both runs.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : SubtreeRoot.Args} {s1₁ s1₂ : State}

theorem P2.ctxZero_eq (P : P2 e₁ e₂ m₁ m₂ a) : ctxZero m₂ a.ctx = ctxZero m₁ a.ctx :=
  P.ctxSZ.2

theorem close_turn_two (Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂) {t₁ t₂ : State} {j : Nat} {pend : Bool}
    {hc₁ hc₂ : ByteArray} {Fr₁ Fr₂ : Frontier}
    (C₁ : CSt e₁ m₁ a s1₁ t₁ j pend hc₁ Fr₁) (C₂ : CSt e₂ m₂ a s1₂ t₂ j pend hc₂ Fr₂) (hj : j < dp m₁ a) :
    ∃ u₁ u₂ evs₁ evs₂ p' h₁' h₂', Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ u₁ evs₁ ∧
      Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ u₂ evs₂ ∧
      CSt e₁ m₁ a s1₁ u₁ (j + 1) p' h₁' Fr₁ ∧ CSt e₂ m₂ a s1₂ u₂ (j + 1) p' h₂' Fr₂ ∧
      SameEv e₁.sha evs₁ evs₂ ∧ LvK a t₁.mem u₁.mem ∧ LvK a t₂.mem u₂.mem := by
  have P := Q.P
  have hj₂ : j < dp m₂ a := by rw [P.dp]; exact hj
  obtain ⟨v₁, sh₁, D₁, x₁, kh₁⟩ := close_head_lv P.he₁ Q.c1₁ Q.so₁ C₁ hj
  obtain ⟨v₂, sh₂, D₂, x₂, kh₂⟩ := close_head_lv P.he₂ Q.c1₂ Q.so₂ C₂ hj₂
  by_cases hb : (mm m₁ a).testBit j
  · have hb₂ : (mm m₂ a).testBit j = true := by rw [P.mm]; exact hb
    obtain ⟨w₁, ev₁, ss₁, O₁, H₁, ks₁⟩ := close_set_x P.he₁ P.A₁ Q.hz Q.c1₁ Q.so₁ D₁ hj x₁ hb
    obtain ⟨w₂, ev₂, ss₂, O₂, H₂, ks₂⟩ := close_set_x P.he₂ P.A₂ Q.hz₂ Q.c1₂ Q.so₂ D₂ hj₂ x₂ hb₂
    obtain ⟨u₁, si₁, E₁, ki₁⟩ := close_inc_lv P.he₁ Q.c1₁ O₁
    obtain ⟨u₂, si₂, E₂, ki₂⟩ := close_inc_lv P.he₂ Q.c1₂ O₂
    refine ⟨u₁, u₂, _, _, true, _, _, sh₁.trans (ss₁.trans si₁), sh₂.trans (ss₂.trans si₂), E₁, E₂, ?_,
      LvK.trans kh₁ (LvK.trans ks₁ ki₁), LvK.trans kh₂ (LvK.trans ks₂ ki₂)⟩
    rw [P.hN, P.ctxZero_eq] at H₂
    refine SameEv.append (SameEv.of_eq (by rw [P.S0, P.hb])) (SameEv.append
      (hashEv_two P H₁ H₂ (by rw [P.S0, P.hb]) (by rw [P.S0, P.hb]) (by decide)) (SameEv.of_eq (by rw [P.S0, P.hb])))
  · have hb₁ : (mm m₁ a).testBit j = false := by simpa using hb
    have hb₂ : (mm m₂ a).testBit j = false := by rw [P.mm]; exact hb₁
    obtain ⟨w₁, ev₁, ss₁, O₁, F₁, T₁, ks₁⟩ := close_clear_x P.he₁ P.A₁ Q.hz Q.c1₁ Q.so₁ D₁ hj x₁ hb₁
    obtain ⟨w₂, ev₂, ss₂, O₂, F₂, T₂, ks₂⟩ := close_clear_x P.he₂ P.A₂ Q.hz₂ Q.c1₂ Q.so₂ D₂ hj₂ x₂ hb₂
    obtain ⟨u₁, si₁, E₁, ki₁⟩ := close_inc_lv P.he₁ Q.c1₁ O₁
    obtain ⟨u₂, si₂, E₂, ki₂⟩ := close_inc_lv P.he₂ Q.c1₂ O₂
    refine ⟨u₁, u₂, _, _, pend, _, _, sh₁.trans (ss₁.trans si₁), sh₂.trans (ss₂.trans si₂), E₁, E₂, ?_,
      LvK.trans kh₁ (LvK.trans ks₁ ki₁), LvK.trans kh₂ (LvK.trans ks₂ ki₂)⟩
    refine SameEv.append (SameEv.of_eq (by rw [P.S0, P.hb])) (SameEv.append ?_ (SameEv.of_eq (by rw [P.S0, P.hb])))
    cases pend with
    | false => rw [F₁ rfl, F₂ rfl]; exact SameEv.of_eq (by rw [P.S0, P.hb])
    | true =>
      have H₂ := T₂ rfl
      rw [P.hN, P.ctxZero_eq] at H₂
      exact hashEv_two P (T₁ rfl) H₂ (by rw [P.S0, P.hb]) rfl (by decide)

theorem close_loop_two (Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂) {Fr₁ Fr₂ : Frontier} :
    ∀ n j pend hc₁ hc₂ t₁ t₂, dp m₁ a - j = n → j ≤ dp m₁ a →
      CSt e₁ m₁ a s1₁ t₁ j pend hc₁ Fr₁ → CSt e₂ m₂ a s1₂ t₂ j pend hc₂ Fr₂ →
      ∃ u₁ u₂ evs₁ evs₂ p' h₁' h₂', Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ u₁ evs₁ ∧
        Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ u₂ evs₂ ∧
        CSt e₁ m₁ a s1₁ u₁ (dp m₁ a) p' h₁' Fr₁ ∧ CSt e₂ m₂ a s1₂ u₂ (dp m₂ a) p' h₂' Fr₂ ∧
        SameEv e₁.sha evs₁ evs₂ ∧ LvK a t₁.mem u₁.mem ∧ LvK a t₂.mem u₂.mem
  | 0, j, pend, hc₁, hc₂, t₁, t₂, hn, hj, C₁, C₂ => by
    have hjd : j = dp m₁ a := by omega
    rw [Q.P.dp, ← hjd]
    exact ⟨t₁, t₂, [], [], pend, hc₁, hc₂, Seg.nil _, Seg.nil _, C₁, C₂, SameEv.refl _ _, LvK.refl _ _, LvK.refl _ _⟩
  | n + 1, j, pend, hc₁, hc₂, t₁, t₂, hn, hj, C₁, C₂ => by
    obtain ⟨u1₁, u1₂, evs1₁, evs1₂, p1, h1₁, h1₂, sg1₁, sg1₂, N₁, N₂, se1, kt₁, kt₂⟩ :=
      close_turn_two Q C₁ C₂ (by omega)
    obtain ⟨u₁, u₂, evs2₁, evs2₂, p', h₁', h₂', sg2₁, sg2₂, M₁, M₂, se2, kl₁, kl₂⟩ :=
      close_loop_two Q n (j + 1) p1 h1₁ h1₂ u1₁ u1₂ (by omega) (by omega) N₁ N₂
    exact ⟨u₁, u₂, _, _, p', h₁', h₂', sg1₁.trans sg2₁, sg1₂.trans sg2₂, M₁, M₂, se1.append se2, LvK.trans kt₁ kl₁, LvK.trans kt₂ kl₂⟩

end

end Ssz.ARM64.ssz_subtree_root
