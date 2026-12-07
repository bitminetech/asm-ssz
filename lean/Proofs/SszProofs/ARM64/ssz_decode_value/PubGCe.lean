import SszProofs.ARM64.ssz_decode_value.PubGCd

/-!
Public trace, group C (label 20), part 5: the two-run loop and `pathCP`.

- `c_iter_two`: one entry of the loop in both runs (the events before the call, the call with the callee's
  events by `IHypP`, the events after), with the continuation for the next entry; a refusal of the call ends
  both runs at label 280 (`tail_err_n`).
- `c_loop_two`: the loop; its end goes to `J288P`.
- `pathCP`: **`PathCP`** (the label 20 statement `J20P`), unconditional: the references used are the proved
  `errNZ`, `callStores` and `equalB` (through `ihG`).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef TypeNode)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Ssz.Proofs.Reference.DecodeMeasureWrap (wrapSlot wrapState)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem pr_T0 (pr : Pr e₁ e₂ m₁ m₂ a) : (T0 e₂).sp = (T0 e₁).sp := by
  rw [sp_T0, sp_T0]; unfold S0; rw [pr.sp]

theorem pr_S0 (pr : Pr e₁ e₂ m₁ m₂ a) : S0 e₂.state = S0 e₁.state := by
  unfold S0; rw [pr.sp]

theorem two_of_eq {t₁ u₁ t₂ u₂ : State} {L₁ L₂ : List Event} (s₁ : Seg e₁.base e₁.sha (ret e₁) t₁ u₁ L₁)
    (s₂ : Seg e₂.base e₂.sha (ret e₂) t₂ u₂ L₂) (h : L₁ = L₂) : Two e₁ e₂ t₁ u₁ t₂ u₂ :=
  ⟨L₁, L₂, s₁, s₂, h⟩

theorem pr_el (pr : Pr e₁ e₂ m₁ m₂ a) (hel : (nd m₁ a).element < (D m₁ a).nodesCount) : el m₂ a = el m₁ a := by
  have he₁ := pr.he₁
  have haC : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (pr.ag q hq).symm
  obtain ⟨hS, -⟩ := nums_frame_narrow he₁ haC
  have ra := refAgree_of_pr pr
  unfold el
  rw [ra.nd]
  exact Ssz.Proofs.Reference.Frame.nodeRec_same hS hel

/-- One entry of the loop in both runs. -/
theorem c_iter_two (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (F₁ : CFacts m₁ a) (F₂ : CFacts m₂ a)
    {k : Nat} {u₁ u₂ : State} {evs₁ evs₂ : List Event} {stk : DState}
    (I₁ : CIn e₁ m₁ a k u₁ evs₁ stk) (I₂ : CIn e₂ m₂ a k u₂ evs₂ stk) (hkl : k < (nd m₁ a).length)
    (next : ∀ u₁' evs₁' u₂' evs₂' st'', CIn e₁ m₁ a (k + 1) u₁' evs₁' st'' → CIn e₂ m₂ a (k + 1) u₂' evs₂' st'' →
      RestTwo e₁ e₂ u₁' u₂') : RestTwo e₁ e₂ u₁ u₂ := by
  have ra := refAgree_of_pr pr
  have hkl₂ : k < (nd m₂ a).length := by rw [ra.nd]; exact hkl
  have hel₂ : el m₂ a = el m₁ a := pr_el pr F₁.hel
  have hNA : (D m₂ a).nodeAddr (nd m₂ a).element = (D m₁ a).nodeAddr (nd m₁ a).element := by
    rw [ra.nd, pr_nodeAddr pr]
  obtain ⟨w₁, ew₁, cw₁, sg₁, pc₁, x24₁, kp₁, mem₁⟩ := c_pre pr.he₁ pr.A₁ F₁ I₁ hkl
  obtain ⟨w₂, ew₂, cw₂, sg₂, pc₂, x24₂, kp₂, mem₂⟩ := c_pre pr.he₂ pr.A₂ F₂ I₂ hkl₂
  have T1 : Two e₁ e₂ u₁ w₁ u₂ w₂ :=
    two_of_eq sg₁ sg₂ (by unfold preEv; rw [pr.base, ← pr_T0 pr, hNA])
  have hfix₁ := c_elfix pr.he₁ F₁.hs F₁.hk7
  have hfix₂ := c_elfix pr.he₂ F₂.hs F₂.hk7
  have hdc₁ : TopCall m₁ a (nd m₁ a).element
      ⟨(slotRef m₁ a).p + k * (el m₁ a).memSize, (slotRef m₁ a).b, Ssz.Layout.formPlace⟩ (el m₁ a).sszSize stk :=
    DecCall.vec F₁.hpl F₁.hs F₁.hk9 F₁.hk7 F₁.hsc k hkl stk I₁.walk
  have hdc₂ : TopCall m₂ a (nd m₂ a).element
      ⟨(slotRef m₂ a).p + k * (el m₂ a).memSize, (slotRef m₂ a).b, Ssz.Layout.formPlace⟩ (el m₂ a).sszSize stk :=
    DecCall.vec F₂.hpl F₂.hs F₂.hk9 F₂.hk7 F₂.hsc k hkl₂ stk I₂.walk
  have ht : (⟨(slotRef m₂ a).p + k * (el m₂ a).memSize, (slotRef m₂ a).b, Ssz.Layout.formPlace⟩ : SlotRef) =
      ⟨(slotRef m₁ a).p + k * (el m₁ a).memSize, (slotRef m₁ a).b, Ssz.Layout.formPlace⟩ := by
    rw [ra.slot, hel₂]
  have hj : (nd m₂ a).element = (nd m₁ a).element := by rw [ra.nd]
  have hsc : (el m₂ a).sszSize = (el m₁ a).sszSize := by rw [hel₂]
  -- the child's setup mode, the same in both runs
  obtain ⟨t0, st0, hw₁⟩ : ∃ (t0 : SlotRef) (st0 : DState),
      (writes m₁ a = true ∧ t0 = ⟨(slotRef m₁ a).p + k * (el m₁ a).memSize, (slotRef m₁ a).b, Ssz.Layout.formPlace⟩ ∧
        st0 = stk) ∨
      (writes m₁ a = false ∧
        t0 = wrapSlot ⟨(slotRef m₁ a).p + k * (el m₁ a).memSize, (slotRef m₁ a).b, Ssz.Layout.formPlace⟩ ∧
        st0 = wrapState stk) := by
    by_cases hwr : writes m₁ a = true
    · exact ⟨_, _, Or.inl ⟨hwr, rfl, rfl⟩⟩
    · exact ⟨_, _, Or.inr ⟨by simpa using hwr, rfl, rfl⟩⟩
  have hw₂ : (writes m₂ a = true ∧
        t0 = ⟨(slotRef m₂ a).p + k * (el m₂ a).memSize, (slotRef m₂ a).b, Ssz.Layout.formPlace⟩ ∧ st0 = stk) ∨
      (writes m₂ a = false ∧
        t0 = wrapSlot ⟨(slotRef m₂ a).p + k * (el m₂ a).memSize, (slotRef m₂ a).b, Ssz.Layout.formPlace⟩ ∧
        st0 = wrapState stk) := by
    rcases hw₁ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by rw [ra.writes]; exact h1, by rw [h2, ht], h3⟩
    · exact Or.inr ⟨by rw [ra.writes]; exact h1, by rw [h2, ht], h3⟩
  have hvf : (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace := by
    show (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace; decide
  obtain ⟨v₁, g₁, e₁', c₁⟩ := de_call_c_x errNZ callStores pr.he₁ pr.A₁ cw₁ (off := _) i5548 (by decide) pc₁
    (by rw [kp₁ _ (by decide), I₁.x28]) (by rw [kp₁ _ (by decide)]; exact I₁.x23) hvf x24₁
    (by rw [kp₁ _ (by decide)]; exact I₁.x26) (g_cur I₁.cur mem₁) I₁.si hdc₁ rfl hfix₁ hw₁
  obtain ⟨v₂, g₂, e₂', c₂⟩ := de_call_c_x errNZ callStores pr.he₂ pr.A₂ cw₂ (off := _) i5548 (by decide) pc₂
    (by rw [kp₂ _ (by decide), I₂.x28]) (by rw [kp₂ _ (by decide)]; exact I₂.x23) hvf x24₂
    (by rw [kp₂ _ (by decide)]; exact I₂.x26) (g_cur I₂.cur mem₂) I₂.si hdc₂ rfl hfix₂ hw₂
  have c₂' := CCall.cast hj ht hsc rfl rfl rfl c₂
  have hS := c_call_two pr ihp cw₁ cw₂ c₁ c₂'
  have T2 : Two e₁ e₂ w₁ v₁ w₂ v₂ :=
    two_of_eq c₁.seg c₂.seg (by unfold deEv; rw [pr.base, ← pr_T0 pr, pr_S0 pr])
  have T3 : Two e₁ e₂ v₁ g₁ v₂ g₂ := ⟨_, _, c₁.segC, c₂.segC, hS⟩
  have T123 := (T1.trans T2).trans T3
  have kk₁ : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 24#5 → g₁.readReg64 (.gpr j) = u₁.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [c₁.kept j h1 h2, kp₁ j h3]
  have kk₂ : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 24#5 → g₂.readReg64 (.gpr j) = u₂.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [c₂.kept j h1 h2, kp₂ j h3]
  have hk₂ := kid_agree pr hdc₁
  have r₂ := c₂'.res
  have r₁ := c₁.res
  rw [hk₂] at r₂
  revert r₁ r₂
  cases hk : kid m₁ a (nd m₁ a).element
      ⟨(slotRef m₁ a).p + k * (el m₁ a).memSize, (slotRef m₁ a).b, Ssz.Layout.formPlace⟩ (el m₁ a).sszSize stk with
  | error c =>
    intro r₂ r₁
    obtain ⟨h0₁, hc⟩ := r₁
    obtain ⟨h0₂, -⟩ := r₂
    have hw₁' : wv m₁ a = .error c := c_err F₁ hkl I₁.walk hk
    have hw₂' : wv m₂ a = .error c := by rw [ra.verdict]; exact hw₁'
    obtain ⟨z₁, ez₁, sz₁, D₁⟩ := c_post_err pr.A₁ c₁.coreG c₁.pcG h0₁ hc hw₁'
    obtain ⟨z₂, ez₂, sz₂, D₂⟩ := c_post_err pr.A₂ c₂.coreG c₂.pcG h0₂ hc hw₂'
    have T4 : Two e₁ e₂ g₁ z₁ g₂ z₂ := two_of_eq sz₁ sz₂ (by rw [pr.base, ← pr_T0 pr])
    exact (T123.trans T4).rest (tail_err_n e₁ e₂ m₁ m₂ a pr z₁ ez₁ z₂ ez₂ c D₁ D₂)
  | ok st'' =>
    intro r₂ r₁
    obtain ⟨h0₁, cur₁, si₁⟩ := r₁
    obtain ⟨h0₂, cur₂, si₂⟩ := r₂
    have hk₂' : kid m₂ a (nd m₂ a).element
        ⟨(slotRef m₂ a).p + k * (el m₂ a).memSize, (slotRef m₂ a).b, Ssz.Layout.formPlace⟩ (el m₂ a).sszSize stk =
        .ok st'' := by rw [hj, ht, hsc, hk₂, hk]
    obtain ⟨z₁, ez₁, sz₁, J₁⟩ := c_post_ok pr.he₁ pr.A₁ F₁ I₁ hkl c₁.coreG c₁.pcG kk₁ h0₁ cur₁ si₁ hk
    obtain ⟨z₂, ez₂, sz₂, J₂⟩ := c_post_ok pr.he₂ pr.A₂ F₂ I₂ hkl₂ c₂.coreG c₂.pcG kk₂ h0₂ cur₂ si₂ hk₂'
    have T4 : Two e₁ e₂ g₁ z₁ g₂ z₂ := two_of_eq sz₁ sz₂ (by unfold postOkEv; rw [pr.base, ← pr_T0 pr, hNA])
    exact (T123.trans T4).rest (next z₁ ez₁ z₂ ez₂ st'' J₁ J₂)

/-- The loop, entry by entry; its end goes to label 288. -/
theorem c_loop_two (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (j288 : J288P e₁ e₂ m₁ m₂ a)
    (F₁ : CFacts m₁ a) (F₂ : CFacts m₂ a) :
    ∀ n k u₁ evs₁ u₂ evs₂ stk, (nd m₁ a).length - k = n → CIn e₁ m₁ a k u₁ evs₁ stk →
      CIn e₂ m₂ a k u₂ evs₂ stk → RestTwo e₁ e₂ u₁ u₂
  | 0, k, u₁, evs₁, u₂, evs₂, stk, hn, I₁, I₂ => by
    have ra := refAgree_of_pr pr
    have hk : k = (nd m₁ a).length := by have := I₁.kle; omega
    subst hk
    have I₂' : CIn e₂ m₂ a (nd m₂ a).length u₂ evs₂ stk := by rw [ra.nd]; exact I₂
    obtain ⟨z₁, ez₁, sg₁, c₁, p₁, cu₁, hst⟩ := c_exit_run pr.A₁ F₁ I₁
    obtain ⟨z₂, ez₂, sg₂, c₂, p₂, cu₂, -⟩ := c_exit_run pr.A₂ F₂ I₂'
    have T := two_of_eq sg₁ sg₂ (by rw [pr.base, ← pr_T0 pr])
    exact T.rest (j288 z₁ ez₁ z₂ ez₂ stk hst ⟨c₁, p₁, cu₁⟩ ⟨c₂, p₂, cu₂⟩)
  | n + 1, k, u₁, evs₁, u₂, evs₂, stk, hn, I₁, I₂ =>
    c_iter_two pr ihp F₁ F₂ I₁ I₂ (by omega) fun u₁' evs₁' u₂' evs₂' st'' J₁ J₂ =>
      c_loop_two pr ihp j288 F₁ F₂ n (k + 1) u₁' evs₁' u₂' evs₂' st'' (by omega) J₁ J₂

end

/-- **Group C for two runs.** -/
theorem pathCP : PathCP := by
  intro e₁ e₂ m₁ m₂ a pr ihp j288 hpl hs hk7 u₁ evs₁ u₂ evs₂ A₁ A₂
  have ra := refAgree_of_pr pr
  have hpl₂ : (slotRef m₂ a).form = Ssz.Layout.formPlace := by rw [ra.slot]; exact hpl
  have hs₂ : (nd m₂ a).sszSize ≠ 0 := by rw [ra.nd]; exact hs
  have hk7₂ : (nd m₂ a).kind = Ssz.Layout.kindVector := by rw [ra.nd]; exact hk7
  by_cases hsc : scope m₁ a = (nd m₁ a).sszSize
  · have hsc₂ : scope m₂ a = (nd m₂ a).sszSize := by rw [ra.scope, ra.nd]; exact hsc
    have F₁ := c_facts pr.he₁ hpl hs hk7 hsc
    have F₂ := c_facts pr.he₂ hpl₂ hs₂ hk7₂ hsc₂
    obtain ⟨v₁, ev₁, sg₁, I₁⟩ := c_head_ok pr.he₁ pr.A₁ A₁.core A₁.pc hpl hs hk7 A₁.regs A₁.x10 A₁.cur hsc
    obtain ⟨v₂, ev₂, sg₂, I₂⟩ := c_head_ok pr.he₂ pr.A₂ A₂.core A₂.pc hpl₂ hs₂ hk7₂ A₂.regs A₂.x10 A₂.cur hsc₂
    have hst0 : st0 m₂ a = st0 m₁ a := by unfold st0; rw [ra.pos, ra.next hpl]
    have I₂' : CIn e₂ m₂ a 0 v₂ ev₂ (st0 m₁ a) := by rw [← hst0]; exact I₂
    have T := two_of_eq sg₁ sg₂ (by unfold cHeadEv; rw [pr.base, ← pr_T0 pr])
    exact T.rest (c_loop_two pr ihp j288 F₁ F₂ _ 0 v₁ ev₁ v₂ ev₂ (st0 m₁ a) rfl I₁ I₂')
  · have hsc₂ : ¬scope m₂ a = (nd m₂ a).sszSize := by rw [ra.scope, ra.nd]; exact hsc
    obtain ⟨v₁, ev₁, sg₁, D₁⟩ := c_head_err pr.he₁ pr.A₁ A₁.core A₁.pc hpl hs hk7 A₁.regs A₁.x10 hsc
    obtain ⟨v₂, ev₂, sg₂, D₂⟩ := c_head_err pr.he₂ pr.A₂ A₂.core A₂.pc hpl₂ hs₂ hk7₂ A₂.regs A₂.x10 hsc₂
    have T := two_of_eq sg₁ sg₂ (by rw [pr.base, ← pr_T0 pr])
    exact T.rest (tail_err_n e₁ e₂ m₁ m₂ a pr v₁ ev₁ v₂ ev₂ 2 D₁ D₂)

end Ssz.ARM64.ssz_decode_value.Pub
