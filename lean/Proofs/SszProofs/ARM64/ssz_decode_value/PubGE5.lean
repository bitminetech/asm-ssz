import SszProofs.ARM64.ssz_decode_value.PubGE4

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (pev)
open Ssz.Layout (SlotRef)
open Ssz.Reference (DState u32At checkOffsets)
open Ssz.Proofs.Reference.CallSite.DecodeRel (nestedStop nestedStep varTable)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem e_offset_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (pr : Pr e₁ e₂ m₁ m₂ a) {x : Nat} (hx : pos m₁ a ≤ x)
    (hfit : x + 4 ≤ endAddr m₁ a) : u32At m₂ x = u32At m₁ x := by
  have := pe_e63 pr.he₁
  have hb : Ssz.Proofs.Reference.DecodeAgree.EncSame m₁ m₂ (pos m₁ a) (endAddr m₁ a) :=
    Ssz.Proofs.Reference.Frame.sameBytes_of_agree
      (fun q hq => (pr.ag q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq)))))).symm) (by omega)
  exact Ssz.Proofs.Reference.DecodeAgree.enc_u32 hb hx hfit

/-- The compared runs visit the same offset entries and make the same recursive calls. -/
theorem nested_loop_trace {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {r b count : Nat} {stp : DState} (F₁ : NF m₁ a r b stp count) (F₂ : NF m₂ a r b stp count) :
    ∀ remaining k u₁ evs₁ u₂ evs₂ stk, count - k = remaining →
      NIP e₁ m₁ a r b stp count k u₁ evs₁ stk → NIP e₂ m₂ a r b stp count k u₂ evs₂ stk →
      RestTwo e₁ e₂ u₁ u₂ := by
  have ra := refAgree_of_pr pr
  have hsp := pge_T0 pr
  have hS := pge_S0 pr
  intro remaining
  induction remaining with
  | zero =>
    intro k u₁ evs₁ u₂ evs₂ stk hn I₁ I₂
    have hk : k = count := by have := I₁.kle; omega
    subst hk
    obtain ⟨v₁, s₁, a₁, hs₁⟩ := n_exit_trace pr.A₁ F₁ I₁
    obtain ⟨v₂, s₂, a₂, _⟩ := n_exit_trace pr.A₂ F₂ I₂
    exact (two_of_pr s₁ s₂ (by rw [pr.base, hsp])).rest (J v₁ _ v₂ _ stk hs₁ a₁ a₂)
  | succ n ih =>
    intro k u₁ evs₁ u₂ evs₂ stk hn I₁ I₂
    have hkl : k < count := by omega
    have offEq (j : Nat) (hj : j < count) :
        u32At m₂ (pos m₂ a + 4 * j) = u32At m₁ (pos m₁ a + 4 * j) := by
      rw [ra.pos]
      exact e_offset_agree pr (by omega) (by have := F₁.fit; omega)
    have stopEq : nestedStop m₂ (pos m₂ a) (scope m₂ a) count k =
        nestedStop m₁ (pos m₁ a) (scope m₁ a) count k := by
      unfold nestedStop
      by_cases hj : k + 1 < count
      · rw [if_pos hj, if_pos hj, offEq (k + 1) hj]
      · rw [if_neg hj, if_neg hj, ra.scope]
    have scopeEq : nestedStop m₂ (pos m₂ a) (scope m₂ a) count k - u32At m₂ (pos m₂ a + 4 * k) =
        nestedStop m₁ (pos m₁ a) (scope m₁ a) count k - u32At m₁ (pos m₁ a + 4 * k) := by
      rw [stopEq, offEq k hkl]
    obtain ⟨v₁, a₁, pc₁, x28₁, x15₁, x26₁, cur₁, keep₁, mem₁, top₁⟩ := n_pre_trace pr.he₁ pr.A₁ F₁ I₁ hkl
    obtain ⟨v₂, a₂, pc₂, x28₂, x15₂, x26₂, cur₂, keep₂, mem₂, top₂⟩ := n_pre_trace pr.he₂ pr.A₂ F₂ I₂ hkl
    have front := two_of_pr a₁.seg a₂.seg (by rw [pr.base, hsp, hS, ra.pos])
    rw [scopeEq] at x15₂
    rw [ra.nd] at x26₂
    have top₂' : TopCall m₂ a (nd m₁ a).element ⟨stk.next, stk.next, Ssz.Layout.formNested⟩
        (nestedStop m₁ (pos m₁ a) (scope m₁ a) count k - u32At m₁ (pos m₁ a + 4 * k)) stk := by
      rw [← ra.nd, ← scopeEq]; exact top₂
    obtain ⟨g₁, g₂, _, _, mid, cg₁, cg₂, pg₁, pg₂, kg₁, kg₂, fr₁, fr₂, res₁, res₂⟩ :=
      pge_de_call errNZ callStores pr ihp a₁.core a₂.core dc7000 pc₁ pc₂ (by decide) (by decide)
        i8284 (by decide) (by decide) (by decide) (by decide)
        x28₁ x28₁ (by change (1#16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formNested; decide) x15₁ x26₁ x28₂ x28₂ x15₂ x26₂ cur₁ I₁.si top₁ cur₂ I₂.si top₂'
    have kidEq := kid_agree_e pr top₁
    rw [kidEq] at res₂
    revert res₁ res₂
    cases hk : kid m₁ a (nd m₁ a).element ⟨stk.next, stk.next, Ssz.Layout.formNested⟩
        (nestedStop m₁ (pos m₁ a) (scope m₁ a) count k - u32At m₁ (pos m₁ a + 4 * k)) stk with
    | error c =>
      intro res₁ res₂
      have hv₁ : wv m₁ a = .error c :=
        pe_nested_err F₁.part F₁.walk F₁.hes F₁.hne F₁.htab F₁.hchk hkl I₁.walk hk
      have hv₂ : wv m₂ a = .error c := by rw [ra.verdict]; exact hv₁
      obtain ⟨v₁', s₁, c₁, pc₁', x0₁⟩ := n_post_err_trace pr.A₁ cg₁ pg₁ res₁.1 res₁.2
      obtain ⟨v₂', s₂, c₂, pc₂', x0₂⟩ := n_post_err_trace pr.A₂ cg₂ pg₂ res₂.1 res₂.2
      exact ((front.trans mid).trans (two_of_pr s₁ s₂ (by rw [pr.base, hsp]))).rest
        (pge_here_two pr c₁ c₂ pc₁' pc₂' x0₁ x0₂ hv₁ hv₂)
    | ok st' =>
      intro res₁ res₂
      have hk₂ : nestedStep m₂ (kid m₂ a) (nd m₂ a).element (pos m₂ a) (scope m₂ a) count stk k = .ok st' := by
        unfold nestedStep
        rw [ra.nd, scopeEq, kidEq]
        exact hk
      obtain ⟨f₁, s₁, I₁'⟩ := n_post_ok_trace pr.A₁ I₁ hkl cg₁ pg₁ kg₁ keep₁ fr₁ mem₁ res₁.1 res₁.2.1 res₁.2.2 hk
      obtain ⟨f₂, s₂, I₂'⟩ := n_post_ok_trace pr.A₂ I₂ hkl cg₂ pg₂ kg₂ keep₂ fr₂ mem₂ res₂.1 res₂.2.1 res₂.2.2 hk₂
      exact ((front.trans mid).trans (two_of_pr s₁ s₂ (by rw [pr.base, hsp]))).rest
        (ih (k + 1) f₁ _ f₂ _ st' (by omega) I₁' I₂')

/-- Pair the start of the checked offset table and execute its element loop. -/
theorem pe6916_pair {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (pr : Pr e₁ e₂ m₁ m₂ a) (ih : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event} {r b count : Nat} {stp : DState}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 8164) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 8164)
    (pe₁ : PEAt m₁ a u₁ r b stp) (pe₂ : PEAt m₂ a u₂ r b stp)
    (hes : (en m₁ a).sszSize = 0) (hne : ¬((nd m₁ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₁ a = 0))
    (tab₁ : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) (pos m₁ a) = .ok count)
    (tab₂ : varTable m₂ (nd m₂ a) (scope m₂ a) (endAddr m₂ a) (pos m₂ a) = .ok count)
    (chk₁ : checkOffsets m₁ (pos m₁ a) (scope m₁ a) count = .ok ())
    (chk₂ : checkOffsets m₂ (pos m₂ a) (scope m₂ a) count = .ok ())
    (x27₁ : u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count)
    (x27₂ : u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count)
    (x11₁ : u₁.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m₁ a))
    (x11₂ : u₂.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m₂ a)) : RestTwo e₁ e₂ u₁ u₂ := by
  obtain ⟨ndEq, elemEq, _, scopeEq, _⟩ := sameE_of_pr pr pe₁.seq
  have hes₂ : (en m₂ a).sszSize = 0 := by rw [elemEq]; exact hes
  have hne₂ : ¬((nd m₂ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₂ a = 0) := by
    rw [ndEq, scopeEq]; exact hne
  obtain ⟨F₁, v₁, I₁, s₁⟩ := pe6916_trace pr.he₁ pr.A₁ core₁ pc₁ pe₁ hes hne tab₁ chk₁ x27₁ x11₁
  obtain ⟨F₂, v₂, I₂, s₂⟩ := pe6916_trace pr.he₂ pr.A₂ core₂ pc₂ pe₂ hes₂ hne₂ tab₂ chk₂ x27₂ x11₂
  have front := two_of_pr s₁ s₂ (by rw [pr.base, pge_T0 pr, pge_S0 pr, (refAgree_of_pr pr).writes])
  exact front.rest (nested_loop_trace pr ih J F₁ F₂ _ 0 v₁ _ v₂ _ _ (Nat.sub_zero _).symm I₁ I₂)

end Ssz.ARM64.ssz_decode_value.Pub
