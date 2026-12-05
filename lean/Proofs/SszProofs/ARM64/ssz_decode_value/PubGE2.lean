import SszProofs.ARM64.ssz_decode_value.PubGE1

/-!
Public trace, group E, part 2: the numbers the two runs of a part of group E share, and the loop over the
fixed size entries for two runs (`pge_e_loop`).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At roundUp8 SlotRef)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Two segments with equal event lists. -/
theorem two_of_pr {t₁ u₁ t₂ u₂ : State} {L₁ L₂ : List Event}
    (s₁ : Seg e₁.base e₁.sha (ret e₁) t₁ u₁ L₁) (s₂ : Seg e₂.base e₂.sha (ret e₂) t₂ u₂ L₂) (h : L₁ = L₂) :
    Two e₁ e₂ t₁ u₁ t₂ u₂ := ⟨L₁, L₂, s₁, s₂, h⟩

theorem pge_T0 (pr : Pr e₁ e₂ m₁ m₂ a) : (T0 e₂).sp = (T0 e₁).sp := by
  rw [sp_T0, sp_T0, pge_S0 pr]

/-- The numbers of a vector or list part that the two runs share. -/
theorem sameE_of_pr (pr : Pr e₁ e₂ m₁ m₂ a)
    (hs : (nd m₁ a).kind = Ssz.Layout.kindVector ∨ (nd m₁ a).kind = Ssz.Layout.kindList) :
    nd m₂ a = nd m₁ a ∧ en m₂ a = en m₁ a ∧ (∀ j, (D m₂ a).nodeAddr j = (D m₁ a).nodeAddr j) ∧
      scope m₂ a = scope m₁ a ∧ cnt m₂ a = cnt m₁ a := by
  have rf := refAgree_of_pr pr
  have ha : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (pr.ag q hq).symm
  obtain ⟨hS, -⟩ := nums_frame_narrow pr.he₁ ha
  have hel := pe_elem pr.he₁ hs
  have hen : en m₂ a = en m₁ a := by
    unfold en; rw [rf.nd]; exact Ssz.Proofs.Reference.Frame.nodeRec_same hS hel
  refine ⟨rf.nd, hen, fun j => Ssz.Proofs.Reference.Frame.nodeAddr_same hS j, rf.scope, ?_⟩
  unfold cnt; rw [rf.scope, hen]

/-- The loop over the fixed size entries (6616) for two runs. -/
theorem pge_e_loop (en' : ErrNZ) (cs : CallStores) (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a)
    (j288 : J288P e₁ e₂ m₁ m₂ a) {r b : Nat} {stp : DState} (F₁ : EF m₁ a r b stp) (F₂ : EF m₂ a r b stp) :
    ∀ n k u₁ evs₁ u₂ evs₂ stk, cnt m₁ a - k = n → EIP e₁ m₁ a r b stp k u₁ evs₁ stk →
      EIP e₂ m₂ a r b stp k u₂ evs₂ stk → RestTwo e₁ e₂ u₁ u₂ := by
  obtain ⟨hnd, hen, hnode, hsc, hcnt⟩ := sameE_of_pr pr F₁.hs
  have hT := pge_T0 pr
  have rf := refAgree_of_pr pr
  intro n
  induction n with
  | zero =>
    intro k u₁ evs₁ u₂ evs₂ stk hn I₁ I₂
    have hk : k = cnt m₁ a := by have := I₁.kle; omega
    subst hk
    have I₂' : EIP e₂ m₂ a r b stp (cnt m₂ a) u₂ evs₂ stk := by rw [hcnt]; exact I₂
    obtain ⟨v₁, s₁, A₁, hs₁⟩ := e_exit_x pr.A₁ F₁ I₁
    obtain ⟨v₂, s₂, A₂, hs₂⟩ := e_exit_x pr.A₂ F₂ I₂'
    have T := two_of_pr s₁ s₂ (by simp only [pr.base, hT])
    exact T.rest (j288 v₁ _ v₂ _ stk hs₁ A₁ A₂)
  | succ n ih =>
    intro k u₁ evs₁ u₂ evs₂ stk hn I₁ I₂
    have hkl : k < cnt m₁ a := by omega
    have hkl₂ : k < cnt m₂ a := by rw [hcnt]; exact hkl
    obtain ⟨v₁, s₁, c₁, p₁, k₁, x24₁, m₁'⟩ := e_pre pr.he₁ pr.A₁ F₁ I₁ hkl
    obtain ⟨v₂, s₂, c₂, p₂, k₂, x24₂, m₂'⟩ := e_pre pr.he₂ pr.A₂ F₂ I₂ hkl₂
    have T1 := two_of_pr s₁ s₂ (by simp only [pr.base, hT, hnd, hnode])
    obtain ⟨k1, k2, k3⟩ := pe_kinds F₁.hs
    obtain ⟨k1', k2', k3'⟩ := pe_kinds F₂.hs
    have h₁ : TopCall m₁ a (nd m₁ a).element ⟨stp.next + k * (en m₁ a).memSize, b, Ssz.Layout.formPlace⟩
        (en m₁ a).sszSize stk :=
      DecCall.elemFixed r b stp F₁.part k1 k2 k3 F₁.hes F₁.h0 F₁.hdiv F₁.hlen k hkl stk I₁.walk
    have h₂ : TopCall m₂ a (nd m₂ a).element ⟨stp.next + k * (en m₂ a).memSize, b, Ssz.Layout.formPlace⟩
        (en m₂ a).sszSize stk :=
      DecCall.elemFixed r b stp F₂.part k1' k2' k3' F₂.hes F₂.h0 F₂.hdiv F₂.hlen k hkl₂ stk I₂.walk
    rw [hnd, hen] at h₂
    obtain ⟨g₁, g₂, L₁, L₂, T2, cg₁, cg₂, pg₁, pg₂, kp₁, kp₂, fr₁, fr₂, res₁, res₂⟩ :=
      pge_de_call en' cs pr ihp c₁ c₂ dc6624 p₁ p₂ (by decide) (by decide) i6660 (by decide) (by decide)
        (by decide) (by decide)
        (by rw [k₁ _ (by decide)]; exact I₁.x28) (by rw [k₁ _ (by decide)]; exact I₁.x23)
        (by show (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace; decide) x24₁
        (by rw [k₁ _ (by decide)]; exact I₁.x26)
        (by rw [k₂ _ (by decide), I₂.x28, hen]) (by rw [k₂ _ (by decide)]; exact I₂.x23)
        (by rw [x24₂, hen]) (by rw [k₂ _ (by decide), I₂.x26, hnd])
        (g_cur I₁.cur m₁') I₁.si h₁ (g_cur I₂.cur m₂') I₂.si h₂
    have T12 := T1.trans T2
    have hk₂ : kid m₂ a (nd m₁ a).element ⟨stp.next + k * (en m₁ a).memSize, b, Ssz.Layout.formPlace⟩
        (en m₁ a).sszSize stk =
        kid m₁ a (nd m₁ a).element ⟨stp.next + k * (en m₁ a).memSize, b, Ssz.Layout.formPlace⟩
          (en m₁ a).sszSize stk := kid_agree_e pr h₁
    rw [hk₂] at res₂
    have kk₁ : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 24#5 → g₁.readReg64 (.gpr j) = u₁.readReg64 (.gpr j) :=
      fun j h1 h2 h3 => by rw [kp₁ j h1 h2, k₁ j h3]
    have kk₂ : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 24#5 → g₂.readReg64 (.gpr j) = u₂.readReg64 (.gpr j) :=
      fun j h1 h2 h3 => by rw [kp₂ j h1 h2, k₂ j h3]
    revert res₁ res₂
    cases hk : kid m₁ a (nd m₁ a).element ⟨stp.next + k * (en m₁ a).memSize, b, Ssz.Layout.formPlace⟩
        (en m₁ a).sszSize stk with
    | error c =>
      intro res₁ res₂
      obtain ⟨h0₁, hc⟩ := res₁
      obtain ⟨h0₂, -⟩ := res₂
      obtain ⟨w₁, sw₁, cw₁, pw₁, x0₁⟩ := e_post_err pr.A₁ cg₁ pg₁ h0₁ hc
      obtain ⟨w₂, sw₂, cw₂, pw₂, x0₂⟩ := e_post_err pr.A₂ cg₂ pg₂ h0₂ hc
      have T3 := two_of_pr sw₁ sw₂ (by simp only [pr.base, hT])
      have hw₁ : wv m₁ a = .error c := pe_fixed_err F₁.walk F₁.hes F₁.h0 F₁.hdiv F₁.hlen hkl I₁.walk hk
      have hw₂ : wv m₂ a = .error c := by rw [rf.verdict]; exact hw₁
      exact (T12.trans T3).rest (pge_here_two pr cw₁ cw₂ pw₁ pw₂ x0₁ x0₂ hw₁ hw₂)
    | ok st'' =>
      intro res₁ res₂
      obtain ⟨h0₁, cur₃₁, si₃₁⟩ := res₁
      obtain ⟨h0₂, cur₃₂, si₃₂⟩ := res₂
      have hwk₁ : decFixedEntries (kid m₁ a) (nd m₁ a).element (k + 1) stp.next (en m₁ a).memSize b
          (en m₁ a).sszSize (elemStart (D m₁ a) (nodeIndex m₁ a) r b (scope m₁ a) stp) = .ok st'' := by
        rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, I₁.walk]; exact hk
      have hwk₂ : decFixedEntries (kid m₂ a) (nd m₂ a).element (k + 1) stp.next (en m₂ a).memSize b
          (en m₂ a).sszSize (elemStart (D m₂ a) (nodeIndex m₂ a) r b (scope m₂ a) stp) = .ok st'' := by
        rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, I₂.walk]
        rw [hnd, hen]
        simpa only [Except.bind, hk₂] using hk
      obtain ⟨w₁, sw₁, E₁⟩ := e_post_ok pr.he₁ pr.A₁ F₁ cg₁ pg₁ h0₁ hkl
        (by rw [kk₁ _ (by decide) (by decide) (by decide)]; exact I₁.x26)
        (by rw [kk₁ _ (by decide) (by decide) (by decide)]; exact I₁.x27)
        (by rw [kk₁ _ (by decide) (by decide) (by decide)]; exact I₁.x28)
        (by rw [kk₁ _ (by decide) (by decide) (by decide)]; exact I₁.x23) cur₃₁ si₃₁ hwk₁
      obtain ⟨w₂, sw₂, E₂⟩ := e_post_ok pr.he₂ pr.A₂ F₂ cg₂ pg₂ h0₂ hkl₂
        (by rw [kk₂ _ (by decide) (by decide) (by decide)]; exact I₂.x26)
        (by rw [kk₂ _ (by decide) (by decide) (by decide)]; exact I₂.x27)
        (by rw [kk₂ _ (by decide) (by decide) (by decide)]; exact I₂.x28)
        (by rw [kk₂ _ (by decide) (by decide) (by decide)]; exact I₂.x23) cur₃₂ si₃₂ hwk₂
      have T3 := two_of_pr sw₁ sw₂ (by simp only [pr.base, hT, hnd, hnode])
      exact (T12.trans T3).rest (ih (k + 1) w₁ _ w₂ _ st'' (by omega) E₁ E₂)

end

end Ssz.ARM64.ssz_decode_value.Pub
