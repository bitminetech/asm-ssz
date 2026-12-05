import SszProofs.RISCV64.ssz_decode_value.PubGD1

/-! Group D for two calls, part 2: the pairs of the blocks of group D (`pair_dPre`, `pair_dErr`,
`pair_dOk`) and the self call for every call (`selfCallAnyPair`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.CallSite.DecodeChild (ChildSetup childArgs TopCall)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C₁ C₂ : Call}

/-- **The self call for every call, two calls** (the pair form of `Good.selfCallAny`). -/
theorem selfCallAnyPair (hHR : HoldsOfResult) (gp : GoodPair C₁ C₂)
    {N : Nat} {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_decode_value.offset)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hcall₁ : TopCall C₁.m C₁.a j t sc st') (hcall₂ : TopCall C₂.m C₂.a j t sc st')
    (hwf₁ : writes C₁.m C₁.a = true → WriteCallF C₁.m C₁.a j t sc st')
    (hwf₂ : writes C₂.m C₂.a = true → WriteCallF C₂.m C₂.a j t sc st')
    (ht : t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64) (hpos : st'.pos < 2 ^ 64)
    (hfp₁ : (writes C₁.m C₁.a = true ∨ (nodeRec (D C₁.m C₁.a) j).sszSize = 0) → t.p < 2 ^ 64 ∧ st'.next < 2 ^ 64)
    {P₁ P₂ : Memory → Prop} (hP₁ : FrameProp C₁ P₁) (hP₂ : FrameProp C₂ P₂)
    {R₁ R₂ : Regs} (r2₁ : R₁ 2 = some (sp1 C₁)) (r10₁ : R₁ 10 = some (ofN C₁.a.ctx))
    (r11₁ : R₁ 11 = some (ofN ((D C₁.m C₁.a).nodeAddr j))) (r12₁ : R₁ 12 = some (sp1 C₁))
    (r13₁ : R₁ 13 = some (cur C₁))
    (r2₂ : R₂ 2 = some (sp1 C₂)) (r10₂ : R₂ 10 = some (ofN C₂.a.ctx))
    (r11₂ : R₂ 11 = some (ofN ((D C₂.m C₂.a).nodeAddr j))) (r12₂ : R₂ 12 = some (sp1 C₂))
    (r13₂ : R₂ 13 = some (cur C₂)) :
    RunPair C₁ C₂ N R₁ R₂ (CallM C₁ t sc st' P₁) (CallM C₂ t sc st' P₂) (N + 4)
      (callView R₁ (codeOf (childOf C₁ j t sc st'))) (callView R₂ (codeOf (childOf C₂ j t sc st')))
      (AfterM C₁ (childOf C₁ j t sc st') P₁) (AfterM C₂ (childOf C₂ j t sc st') P₂) := by
  by_cases hc : writes C₁.m C₁.a = true ∨ (nodeRec (D C₁.m C₁.a) j).sszSize = 0
  · exact selfCallPair hHR gp listed hN even target hcall₁ hcall₂ hwf₁ hwf₂
      ⟨(hfp₁ hc).1, ht⟩ ⟨hpos, (hfp₁ hc).2⟩ hP₁ hP₂ r2₁ r10₁ r11₁ r12₁ r13₁ r2₂ r10₂ r11₂ r12₂ r13₂
  · have hc₂ : ¬(writes C₂.m C₂.a = true ∨ (nodeRec (D C₂.m C₂.a) j).sszSize = 0) :=
      fun h' => hc ((hfpAgree gp.g₁ gp.agree hcall₁).mp h')
    have hw0₁ : writes C₁.m C₁.a = false := by
      cases h : writes C₁.m C₁.a
      · rfl
      · exact absurd (Or.inl h) hc
    have hw0₂ : writes C₂.m C₂.a = false := by
      cases h : writes C₂.m C₂.a
      · rfl
      · exact absurd (Or.inl h) hc₂
    exact selfCallMPair hHR gp listed hN even target hcall₁ hcall₂ hw0₁ hw0₂ (fun h => hc (Or.inr h))
      (fun h => hc₂ (Or.inr h)) ht hpos hP₁ hP₂ r2₁ r10₁ r11₁ r12₁ r13₁ r2₂ r10₂ r11₂ r12₂ r13₂


/-! ## The blocks of group D for two calls -/

theorem pair_dPre (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (d₁ : DFacts C₁) (d₂ : DFacts C₂)
    (hk : (nd C₁).kind = kindContainer) (hk₂ : (nd C₂).kind = kindContainer) :
    RunPair C₁ C₂ 0x12a8 (V30 C₁) (V30 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (st0 C₁) mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ (st0 C₂) mem) 0x12c4 (VD C₁) (VD C₂)
      (CallM C₁ (tD C₁) (scope C₁.m C₁.a) (st0 C₁) (fun _ => True))
      (CallM C₂ (tD C₁) (scope C₁.m C₁.a) (st0 C₁) (fun _ => True)) := by
  have e1 : tD C₂ = tD C₁ := by unfold tD; rw [Agree2.next g₁ h d₁.pl]
  have e2 := Agree2.scope g₁ h
  have e3 := Agree2.st0 g₁ h d₁.pl
  have r₁ := dPre_acc g₁ d₁ hk
  have r₂ := dPre_acc g₂ d₂ hk₂
  have hA : dPre_acc_A (C := C₂) = dPre_acc_A (C := C₁) := by
    unfold dPre_acc_A; simp only [h.base, Agree2.sp1 h, Agree2.cur h]
  rw [hA] at r₂
  have key := RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2
  exact RunPair.mono key (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ h => h) (fun mem hm => by rw [e1, e2, e3] at hm; exact hm)

theorem pair_dErr (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (c : Nat) (hc : c ≠ 0 ∧ c < 2 ^ 64) :
    RunPair C₁ C₂ 0x12c8 (callView (VD C₁) c) (callView (VD C₂) c) (AfterM C₁ (.error c) (fun _ => True))
      (AfterM C₂ (.error c) (fun _ => True)) 0x18fe (viewErr C₁ c) (viewErr C₂ c) (Frm C₁) (Frm C₂) := by
  have r₁ := dErr_acc g₁ c hc
  have r₂ := dErr_acc g₂ c hc
  have hA : dErr_acc_A (C := C₂) = dErr_acc_A (C := C₁) := by
    unfold dErr_acc_A; simp only [h.base]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_dOk (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (d₁ : DFacts C₁) (d₂ : DFacts C₂)
    (st1 : DState) :
    RunPair C₁ C₂ 0x12c8 (callView (VD C₁) 0) (callView (VD C₂) 0) (AfterM C₁ (.ok st1) (fun _ => True))
      (AfterM C₂ (.ok st1) (fun _ => True)) 0x18a2 (viewOk C₁) (viewOk C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (st1.store (partRefWrite (sl C₁).p (next C₁.m C₁.a) (sl C₁).b 1)) mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ (st1.store (partRefWrite (sl C₁).p (next C₁.m C₁.a) (sl C₁).b 1)) mem) := by
  have w := Agree2.ctxWrite g₁ h
  have cv : ∀ mem, (Frm C₂ mem ∧ Cur C₂ (st1.store (partRefWrite (sl C₂).p (next C₂.m C₂.a) (sl C₂).b 1)) mem) →
      (Frm C₂ mem ∧ Cur C₂ (st1.store (partRefWrite (sl C₁).p (next C₁.m C₁.a) (sl C₁).b 1)) mem) :=
    fun mem hm => by rw [Agree2.sl g₁ h, Agree2.next g₁ h d₁.pl] at hm; exact hm
  rcases g₁.ctxW01 with h0 | h1
  · have r₁ := dOk0_acc g₁ st1 h0
    have r₂ := dOk0_acc g₂ st1 (w.trans h0)
    have hA : dOk0_acc_A (C := C₂) = dOk0_acc_A (C := C₁) := by
      unfold dOk0_acc_A; simp only [h.base, Agree2.ctx h]
    rw [hA] at r₂
    exact RunPair.mono (RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2) (fun _ _ h => h) (fun _ _ h => h)
      (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) cv
  · have r₁ := dOk1_acc g₁ d₁ st1 h1
    have r₂ := dOk1_acc g₂ d₂ st1 (w.trans h1)
    have hA : dOk1_acc_A (C := C₂) = dOk1_acc_A (C := C₁) := by
      unfold dOk1_acc_A; simp only [h.base, Agree2.ctx h, Agree2.sl g₁ h]
    rw [hA] at r₂
    exact RunPair.mono (RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2) (fun _ _ h => h) (fun _ _ h => h)
      (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) cv

end

end Ssz.RISCV64.ssz_decode_value.Pub
