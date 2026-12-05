import SszProofs.ARM64.ssz_decode_value.PubGD3
import SszProofs.ARM64.ssz_decode_value.Equal

/-!
Public trace, group D: `pathDP : PathDP`, the label 30 piece for two runs.

From both runs at label 30 (5572): a node that is not a container goes to label 31 (`J31P`) after
5572 and 5576 in both runs (`d_notc`). A container in place (a variable-size container) takes the
self call: 5572 to the BL (`d_pre`), the BL and the callee for both runs (`call_pair`: the callee
entries are a `Pr` pair, `IHypP` gives the rest of both callee runs), then 5624 to label 280 when the
child refused (`d_post_err`, `tail_err_n`) or to label 288 when it accepted (`d_post_ok`, `J288P`).
The two runs agree on the verdict of the child call (`kid_agree`), so both take the same branch.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef)
open Ssz.Reference (DState decStep decFinish partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- A container in place (label 30), two runs. -/
theorem d_cont_pair (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (j288 : J288P e₁ e₂ m₁ m₂ a)
    (hk : (nd m₁ a).kind = Ssz.Layout.kindContainer)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (hpl₁ : (slotRef m₁ a).form = Ssz.Layout.formPlace) (hs0₁ : (nd m₁ a).sszSize = 0)
    (hpl₂ : (slotRef m₂ a).form = Ssz.Layout.formPlace) (hs0₂ : (nd m₂ a).sszSize = 0)
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 5572) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 5572)
    (pg₁ : PartRegs m₁ a u₁ (slotRef m₁ a).p (slotRef m₁ a).b)
    (pg₂ : PartRegs m₂ a u₂ (slotRef m₂ a).p (slotRef m₂ a).b)
    (cur₁ : CurAt m₁ a u₁ (st0 m₁ a)) (cur₂ : CurAt m₂ a u₂ (st0 m₂ a)) : RestTwo e₁ e₂ u₁ u₂ := by
  have ra := refAgree_of_pr pr
  have hS : S0 e₂.state = S0 e₁.state := by unfold S0; rw [pr.sp]
  have hT : (T0 e₂).sp = (T0 e₁).sp := by rw [sp_T0, sp_T0, hS]
  have hk₂ : (nd m₂ a).kind = Ssz.Layout.kindContainer := by rw [ra.nd]; exact hk
  have e0 : st0 m₂ a = st0 m₁ a := by unfold st0; rw [ra.pos, ra.next hpl₁]
  have hn64 := Ssz.Proofs.Reference.DecodeEntry3.next_lt m₁ a
  -- before the call
  obtain ⟨w₁, s₁, c₁, pcw₁, x0₁, x1₁, x2₁, x3₁, wp₁, wb₁, wf₁, ws₁, cu₁, x22₁, x23₁, x26₁⟩ :=
    d_pre pr.he₁ pr.A₁ hk core₁ pc₁ pg₁ cur₁
  obtain ⟨w₂, s₂, c₂, pcw₂, x0₂, x1₂, x2₂, x3₂, wp₂, wb₂, wf₂, ws₂, cu₂, x22₂, x23₂, x26₂⟩ :=
    d_pre pr.he₂ pr.A₂ hk₂ core₂ pc₂ pg₂ cur₂
  have hev : dPreEv e₂.base (T0 e₂).sp (S0 e₂.state) a.cursor = dPreEv e₁.base (T0 e₁).sp (S0 e₁.state) a.cursor := by
    rw [pr.base, hT, hS]
  rw [hev] at s₂ c₂
  have tw₁ : Two e₁ e₂ u₁ w₁ u₂ w₂ := Two.of_eq s₁ s₂
  -- the call
  have h₁ : TopCall m₁ a (nodeIndex m₁ a) ⟨next m₁ a, next m₁ a, Ssz.Layout.formNested⟩ (scope m₁ a) (st0 m₁ a) :=
    DecCall.contPart hpl₁ hs0₁ hk
  have h₂' : TopCall m₂ a (nodeIndex m₂ a) ⟨next m₂ a, next m₂ a, Ssz.Layout.formNested⟩ (scope m₂ a) (st0 m₂ a) :=
    DecCall.contPart hpl₂ hs0₂ hk₂
  have h₂ : TopCall m₂ a (nodeIndex m₁ a) ⟨next m₁ a, next m₁ a, Ssz.Layout.formNested⟩ (scope m₁ a) (st0 m₁ a) := by
    rw [← ra.node, ← ra.next hpl₁, ← ra.scope, ← e0]; exact h₂'
  obtain ⟨f₁, f₂, el₁, el₂, tw₂, co₁, co₂⟩ :=
    call_pair equalB pr ihp (j := nodeIndex m₁ a) (t := ⟨next m₁ a, next m₁ a, Ssz.Layout.formNested⟩)
      (sc := scope m₁ a) (st' := st0 m₁ a) c₁ c₂ pcw₁ pcw₂ (by decide) i5620
      (by rw [pcw₁, BitVec.add_assoc]; rfl) (by rw [pcw₂, BitVec.add_assoc]; rfl)
      x0₁ x1₁ x2₁ x3₁ wp₁ wb₁ wf₁ ws₁
      x0₂ (by rw [x1₂, ra.node]) x2₂ x3₂ (by rw [wp₂, ra.next hpl₁]) (by rw [wb₂, ra.next hpl₁]) wf₂ (by rw [ws₂, ra.scope])
      hn64 hn64 (by change Ssz.Layout.formNested < 2 ^ 64; decide) (u64_lt m₁ _) cu₁ (by rw [← e0]; exact cu₂) (u64_lt m₁ _) hn64 h₁ h₂
  have hkid : kid m₂ a (nodeIndex m₁ a) ⟨next m₁ a, next m₁ a, Ssz.Layout.formNested⟩ (scope m₁ a) (st0 m₁ a) =
      kid m₁ a (nodeIndex m₁ a) ⟨next m₁ a, next m₁ a, Ssz.Layout.formNested⟩ (scope m₁ a) (st0 m₁ a) :=
    kid_agree_d pr.he₁ pr.ag h₁
  have tw₁₂ := tw₁.trans tw₂
  -- the state after the call, per run
  have cc₁ := c₁.ext co₁.seg co₁.ctx co₁.good
    (fun j hj => by rcases hj with rfl | rfl | rfl <;> exact co₁.kept _ (Or.inr ⟨by decide, by decide⟩))
    (fun p hp => by rw [co₁.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)])
  have cc₂ := c₂.ext co₂.seg co₂.ctx co₂.good
    (fun j hj => by rcases hj with rfl | rfl | rfl <;> exact co₂.kept _ (Or.inr ⟨by decide, by decide⟩))
    (fun p hp => by rw [co₂.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)])
  have kp₁ : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → f₁.readReg64 (.gpr j) = w₁.readReg64 (.gpr j) :=
    fun j h1 h2 => co₁.kept j (Or.inr ⟨h1, h2⟩)
  have kp₂ : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → f₂.readReg64 (.gpr j) = w₂.readReg64 (.gpr j) :=
    fun j h1 h2 => co₂.kept j (Or.inr ⟨h1, h2⟩)
  have res₁ := co₁.res
  have res₂ := co₂.res
  rw [hkid] at res₂
  revert res₁ res₂
  cases hk1 : kid m₁ a (nodeIndex m₁ a) ⟨next m₁ a, next m₁ a, Ssz.Layout.formNested⟩ (scope m₁ a) (st0 m₁ a) with
  | error c =>
    intro res₁ res₂
    obtain ⟨v₁, sg₁, D₁⟩ := d_post_err pr.he₁ pr.A₁ hpl₁ hs0₁ hk cc₁ (by rw [co₁.pc]) res₁.1 res₁.2 hk1
    obtain ⟨v₂, sg₂, D₂⟩ := d_post_err pr.he₂ pr.A₂ hpl₂ hs0₂ hk₂ cc₂ (by rw [co₂.pc]) res₂.1 res₂.2
      (by rw [ra.node, ra.next hpl₁, ra.scope, e0, hkid, hk1])
    have hev2 : dErrEv e₂.base (T0 e₂).sp = dErrEv e₁.base (T0 e₁).sp := by rw [pr.base, hT]
    rw [hev2] at sg₂ D₂
    exact ((tw₁₂.trans (Two.of_eq sg₁ sg₂)).rest (tail_err_n e₁ e₂ m₁ m₂ a pr v₁ _ v₂ _ c D₁ D₂))
  | ok st1 =>
    intro res₁ res₂
    have si₁ : StoresIn m₁ a st1 := call_storesIn pr.he₁ h₁ hk1 (storesIn_nil m₁ a _ _)
    have si₂ : StoresIn m₂ a st1 := call_storesIn pr.he₂ h₂ (by rw [hkid, hk1]) (storesIn_nil m₂ a _ _)
    obtain ⟨v₁, sg₁, A₁⟩ := d_post_ok baseLeI pr.he₁ pr.A₁ hpl₁ hs0₁ cc₁ (by rw [co₁.pc])
      (by rw [kp₁ _ (by decide) (by decide), x22₁]) (by rw [kp₁ _ (by decide) (by decide), x23₁])
      (by rw [kp₁ _ (by decide) (by decide), x26₁]) res₁.1 res₁.2 si₁
    obtain ⟨v₂, sg₂, A₂⟩ := d_post_ok baseLeI pr.he₂ pr.A₂ hpl₂ hs0₂ cc₂ (by rw [co₂.pc])
      (by rw [kp₂ _ (by decide) (by decide), x22₂]) (by rw [kp₂ _ (by decide) (by decide), x23₂])
      (by rw [kp₂ _ (by decide) (by decide), x26₂]) res₂.1 res₂.2 si₂
    have hev2 : dOkEv e₂.base (T0 e₂).sp a.ctx (slotRef m₂ a).p (writes m₂ a) =
        dOkEv e₁.base (T0 e₁).sp a.ctx (slotRef m₁ a).p (writes m₁ a) := by
      rw [pr.base, hT, ra.slot, ra.writes]
    rw [hev2] at sg₂ A₂
    rw [ra.slot, ra.next hpl₁] at A₂
    have hstep : decStep (D m₁ a) m₁ (kid m₁ a) (endAddr m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (scope m₁ a)
        (st0 m₁ a) = decFinish (slotRef m₁ a)
          (.ok (st1.store (partRefWrite (slotRef m₁ a).p (next m₁ a) (slotRef m₁ a).b 1))) := by
      rw [d_step pr.he₁ hpl₁ hs0₁ hk, hk1] <;> rfl
    exact (tw₁₂.trans (Two.of_eq sg₁ sg₂)).rest (j288 v₁ _ v₂ _ _ hstep A₁ A₂)

end

/-- **Piece D.** -/
theorem pathDP : PathDP := by
  intro e₁ e₂ m₁ m₂ a pr ihp j31 j288 u₁ evs₁ u₂ evs₂ r b stp P₁ P₂ h₁ h₂
  have ra := refAgree_of_pr pr
  have hS : S0 e₂.state = S0 e₁.state := by unfold S0; rw [pr.sp]
  have hT : (T0 e₂).sp = (T0 e₁).sp := by rw [sp_T0, sp_T0, hS]
  have k₂ : (nd m₂ a).kind = (nd m₁ a).kind := by rw [ra.nd]
  by_cases hk : (nd m₁ a).kind = Ssz.Layout.kindContainer
  · have hk₂ : (nd m₂ a).kind = Ssz.Layout.kindContainer := by rw [k₂]; exact hk
    obtain ⟨hpl₁, hs0₁, hr₁, hb₁, hst₁⟩ := Or.resolve_left P₁ (fun h => h.2.1 hk)
    obtain ⟨hpl₂, hs0₂, hr₂, hb₂, hst₂⟩ := Or.resolve_left P₂ (fun h => h.2.1 hk₂)
    exact d_cont_pair pr ihp j288 hk hpl₁ hs0₁ hpl₂ hs0₂ h₁.core h₂.core h₁.pc h₂.pc
      (by rw [← hr₁, ← hb₁]; exact h₁.regs) (by rw [← hr₂, ← hb₂]; exact h₂.regs)
      (by rw [← hst₁]; exact h₁.cur) (by rw [← hst₂]; exact h₂.cur)
  · have klt₁ : (nd m₁ a).kind < 2 ^ 64 := by rw [nd, (node_of pr.he₁).2.2]; exact u64_lt m₁ _
    have klt₂ : (nd m₂ a).kind < 2 ^ 64 := by rw [nd, (node_of pr.he₂).2.2]; exact u64_lt m₂ _
    obtain ⟨v₁, s₁, d₁⟩ := d_notc pr.A₁ h₁.core h₁.pc h₁.regs hk h₁.cur klt₁
    obtain ⟨v₂, s₂, d₂⟩ := d_notc pr.A₂ h₂.core h₂.pc h₂.regs (by rw [k₂]; exact hk) h₂.cur klt₂
    have hev : dFrontEv e₂.base (T0 e₂).sp = dFrontEv e₁.base (T0 e₁).sp := by rw [pr.base, hT]
    rw [hev] at s₂ d₂
    exact (Two.of_eq s₁ s₂).rest (j31 v₁ _ v₂ _ r b stp P₁ P₂ hk d₁ d₂)

end Ssz.ARM64.ssz_decode_value.Pub
