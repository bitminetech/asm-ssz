import SszProofs.RISCV64.ssz_decode_value.PubSelf3

/-! The self call for two calls: `childOfAgree`, `selfCallPair`, `selfCallMPair`, `selfCallWAnyPair`. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.CallSite.DecodeChild (ChildSetup childArgs TopCall)
open Ssz.Proofs.Reference.DecodeMeasureWrap (wrapSlot wrapState)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)
open Ssz.Proofs.Reference.Frame

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {C₁ C₂ : Call}

/-- The child calls of the caller's walk are the same for two agreeing calls, at every call that meets
`TopCall`. -/
theorem childOfAgree (g : Good C₁) (h : Agree2 C₁ C₂) {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hcall : TopCall C₁.m C₁.a j t sc st') : childOf C₂ j t sc st' = childOf C₁ j t sc st' := by
  rw [childOf_eq, childOf_eq]
  obtain ⟨hco, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g.ent hcall
  have key := Ssz.Proofs.Reference.DecodeAgree.walk_agree_of_valid (m := C₁.m) (m' := C₂.m) (d := C₁.a.desc)
    (e := endAddr C₁.m C₁.a) (pos0 := pos C₁.m C₁.a) g.ent.1.1 (fun p hp => h.mem p (Or.inl hp))
    (fun p hp => h.mem p (Or.inr (Or.inr (Or.inr (Or.inr hp))))) hco
  obtain ⟨hS, -⟩ := Agree2.nums g h
  have e1 : D C₂.m C₂.a = D C₂.m C₁.a := by unfold D; rw [h.desc]
  have hf : Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D C₂.m C₁.a) =
      Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D C₁.m C₁.a) := by
    unfold Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel; rw [hS.nodesCount]
  rw [e1, Agree2.endAddr g h, hf]
  exact key

/-- The conditions on a call that depend on numbers only. -/
theorem hfpAgree (g : Good C₁) (h : Agree2 C₁ C₂) {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hcall : TopCall C₁.m C₁.a j t sc st') :
    (writes C₂.m C₂.a = true ∨ (nodeRec (D C₂.m C₂.a) j).sszSize = 0) ↔
      (writes C₁.m C₁.a = true ∨ (nodeRec (D C₁.m C₁.a) j).sszSize = 0) := by
  obtain ⟨hS, -⟩ := Agree2.nums g h
  have e1 : D C₂.m C₂.a = D C₂.m C₁.a := by unfold D; rw [h.desc]
  have hj : j < (D C₁.m C₁.a).nodesCount :=
    (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g.ent hcall).1.1.1.1
  rw [Agree2.writes g h, e1, nodeRec_same hS hj]

/-- Bounds of a child call at a `TopCall`: the walk position stays in the encoded bytes. -/
theorem topCall_pos (g : Good C₁) {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hcall : TopCall C₁.m C₁.a j t sc st') :
    pos C₁.m C₁.a ≤ st'.pos ∧ st'.pos ≤ endAddr C₁.m C₁.a := by
  have hp := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g.ent hcall).1
  exact ⟨hp.1.2.1, hp.1.1.2.2.2.1⟩

theorem GoodPair.trSame (gp : GoodPair C₁ C₂) : DecTraceBelow (rank C₂.m C₂.a) := by
  rw [Agree2.rank gp.g₁ gp.agree]; exact gp.tr

/-- `st.pc` of two agreeing calls at the same label. -/
theorem pc_same (h : Agree2 C₁ C₂) {N : Nat} {s₁ s₂ : CPU} {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop}
    (st₁ : St C₁.e.base C₁.e.cpu.mem N R₁ M₁ s₁) (st₂ : St C₂.e.base C₂.e.cpu.mem N R₂ M₂ s₂) :
    s₁.pc = s₂.pc := by
  rw [st₁.pc, st₂.pc, h.base]

/-- **The self call, two calls** (the pair form of `Good.selfCall`). -/
theorem selfCallPair (hHR : HoldsOfResult) (gp : GoodPair C₁ C₂)
    {N : Nat} {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_decode_value.offset)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hcall₁ : TopCall C₁.m C₁.a j t sc st') (hcall₂ : TopCall C₂.m C₂.a j t sc st')
    (hwf₁ : writes C₁.m C₁.a = true → WriteCallF C₁.m C₁.a j t sc st')
    (hwf₂ : writes C₂.m C₂.a = true → WriteCallF C₂.m C₂.a j t sc st')
    (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64)
    (hcur : st'.pos < 2 ^ 64 ∧ st'.next < 2 ^ 64)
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
  intro p₁ p₂ s₁ s₂ st₁ st₂
  obtain ⟨out₁, T₁, u₁⟩ := gp.g₁.selfCallTr hHR gp.tr listed hN even target hcall₁ hwf₁ ht hcur hP₁
    r2₁ r10₁ r11₁ r12₁ r13₁ p₁ s₁ st₁
  obtain ⟨out₂, T₂, u₂⟩ := gp.g₂.selfCallTr hHR gp.trSame listed hN even target hcall₂ hwf₂ ht hcur hP₂
    r2₂ r10₂ r11₂ r12₂ r13₂ p₂ s₂ st₂
  obtain ⟨hp1, hp2⟩ := topCall_pos gp.g₁ hcall₁
  obtain ⟨A, n₁, n₂, cs₁, cs₂, k₁, k₂, sg₁, sg₂⟩ := childPair gp hp1 hp2 (pc_same gp.agree st₁ st₂) T₁ T₂
  exact ⟨out₁, out₂, A, n₁, n₂, cs₁, cs₂, k₁, k₂, sg₁, sg₂, u₁, u₂⟩

/-- **The self call in measure mode, two calls** (the pair form of `Good.selfCallM`). -/
theorem selfCallMPair (hHR : HoldsOfResult) (gp : GoodPair C₁ C₂)
    {N : Nat} {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_decode_value.offset)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hcall₁ : TopCall C₁.m C₁.a j t sc st') (hcall₂ : TopCall C₂.m C₂.a j t sc st')
    (hw0₁ : writes C₁.m C₁.a = false) (hw0₂ : writes C₂.m C₂.a = false)
    (hfix₁ : (nodeRec (D C₁.m C₁.a) j).sszSize ≠ 0) (hfix₂ : (nodeRec (D C₂.m C₂.a) j).sszSize ≠ 0)
    (ht : t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64) (hpos : st'.pos < 2 ^ 64)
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
  intro p₁ p₂ s₁ s₂ st₁ st₂
  obtain ⟨out₁, T₁, u₁⟩ := gp.g₁.selfCallMTr hHR gp.tr listed hN even target hcall₁ hw0₁ hfix₁ ht hpos hP₁
    r2₁ r10₁ r11₁ r12₁ r13₁ p₁ s₁ st₁
  obtain ⟨out₂, T₂, u₂⟩ := gp.g₂.selfCallMTr hHR gp.trSame listed hN even target hcall₂ hw0₂ hfix₂ ht hpos hP₂
    r2₂ r10₂ r11₂ r12₂ r13₂ p₂ s₂ st₂
  obtain ⟨hp1, hp2⟩ := topCall_pos gp.g₁ hcall₁
  obtain ⟨A, n₁, n₂, cs₁, cs₂, k₁, k₂, sg₁, sg₂⟩ :=
    childPair gp (st'' := wrapState st') hp1 hp2 (pc_same gp.agree st₁ st₂) T₁ T₂
  exact ⟨out₁, out₂, A, n₁, n₂, cs₁, cs₂, k₁, k₂, sg₁, sg₂, u₁, u₂⟩

/-- **The self call with the store invariant for every call, two calls** (the pair form of
`Good.selfCallWAny`). -/
theorem selfCallWAnyPair (hHR : HoldsOfResult) (gp : GoodPair C₁ C₂)
    {N : Nat} {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_decode_value.offset)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hcall₁ : TopCall C₁.m C₁.a j t sc st') (hcall₂ : TopCall C₂.m C₂.a j t sc st')
    (hwf₁ : writes C₁.m C₁.a = true → WriteCallF C₁.m C₁.a j t sc st')
    (hwf₂ : writes C₂.m C₂.a = true → WriteCallF C₂.m C₂.a j t sc st')
    (ht : t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64) (hpos : st'.pos < 2 ^ 64)
    (hfp₁ : (writes C₁.m C₁.a = true ∨ (nodeRec (D C₁.m C₁.a) j).sszSize = 0) → t.p < 2 ^ 64 ∧ st'.next < 2 ^ 64)
    (si₁ : WalkStoresIn C₁.m C₁.a st') (si₂ : WalkStoresIn C₂.m C₂.a st')
    {P₁ P₂ : Memory → Prop} (hP₁ : FrameProp C₁ P₁) (hP₂ : FrameProp C₂ P₂)
    {R₁ R₂ : Regs} (r2₁ : R₁ 2 = some (sp1 C₁)) (r10₁ : R₁ 10 = some (ofN C₁.a.ctx))
    (r11₁ : R₁ 11 = some (ofN ((D C₁.m C₁.a).nodeAddr j))) (r12₁ : R₁ 12 = some (sp1 C₁))
    (r13₁ : R₁ 13 = some (cur C₁))
    (r2₂ : R₂ 2 = some (sp1 C₂)) (r10₂ : R₂ 10 = some (ofN C₂.a.ctx))
    (r11₂ : R₂ 11 = some (ofN ((D C₂.m C₂.a).nodeAddr j))) (r12₂ : R₂ 12 = some (sp1 C₂))
    (r13₂ : R₂ 13 = some (cur C₂)) :
    RunPair C₁ C₂ N R₁ R₂ (CallM C₁ t sc st' P₁) (CallM C₂ t sc st' P₂) (N + 4)
      (callView R₁ (codeOf (childOf C₁ j t sc st'))) (callView R₂ (codeOf (childOf C₂ j t sc st')))
      (AfterMW C₁ (childOf C₁ j t sc st') P₁) (AfterMW C₂ (childOf C₂ j t sc st') P₂) := by
  refine RunPair.mono (R₁a := R₁) (R₂a := R₂) (R₁b := callView R₁ (codeOf (childOf C₁ j t sc st')))
    (R₂b := callView R₂ (codeOf (childOf C₂ j t sc st')))
    (M₁b := AfterM C₁ (childOf C₁ j t sc st') P₁) (M₂b := AfterM C₂ (childOf C₂ j t sc st') P₂)
    ?_ (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ h => ⟨h, fun _ e => gp.g₁.walkCall hcall₁ si₁ e⟩) (fun _ h => ⟨h, fun _ e => gp.g₂.walkCall hcall₂ si₂ e⟩)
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

end

end Ssz.RISCV64.ssz_decode_value.Pub
