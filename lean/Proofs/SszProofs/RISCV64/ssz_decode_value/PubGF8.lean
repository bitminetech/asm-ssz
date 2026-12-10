import SszProofs.RISCV64.ssz_decode_value.PubGF7

/-! Group F for two calls, part 8: one field of pass 1 for two calls (`iter41VPair`, `iter41FPair`),
pass 1 by induction (`loop41Pair`) and label 40 up to the state after pass 1 (`out40Pair_of`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall FieldsAt fields_err)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.Frame

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

set_option hygiene false in
local macro "endF" : tactic =>
  `(tactic| (rw [hA] at r₂; exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2))

set_option hygiene false in
local macro "agrF" : tactic =>
  `(tactic| (simp only [h.base, h.sp, Agree2.sp1 h, Agree2.cur h, Agree2.ctx h, Agree2.node h, fAddr_same g₁ h]))

section
variable {C₁ C₂ : Call}

/-! ## The blocks of a fixed field -/

theorem pair_pre41F (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat}
    (hk : k < (fRecs C₁).length) (hv : fieldVariable (fR C₁ k hk) = false) {st : DState}
    {j : Nat} {t : SlotRef} {sc : Nat} (hj : j = (fR C₁ k hk).node)
    (ht : t = ⟨(sl C₁).p + (fR C₁ k hk).memOffset, (sl C₁).p, formPlace⟩)
    (hsc : sc = (nodeRec (D C₁.m C₁.a) (fR C₁ k hk).node).sszSize) :
    RunPair C₁ C₂ 0x180c (V41 C₁ k) (V41 C₂ k) (M41 C₁ k st) (M41 C₂ k st) 0x186a
      (WJ C₁ (ofN (fAddr C₁ k)) j) (WJ C₂ (ofN (fAddr C₂ k)) j)
      (CallM C₁ t sc st (LocW C₁ (loc41 C₁ k))) (CallM C₂ t sc st (LocW C₂ (loc41 C₂ k))) := by
  subst hj ht hsc
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hk₂ := gf_k₂ g₁ h h40 hk
  have hf : fR C₂ k hk₂ = fR C₁ k hk := fR_same g₁ h h40 hk₂ hk
  obtain ⟨hjn, -, -⟩ := fFacts g₁.ent h40.kind hk
  have r₁ := pre41F_acc g₁ h40 hk hv st
  have r₂ := pre41F_acc g₂ h40₂ hk₂ (gf_var₂ g₁ h h40 hk hv) st
  have hA : pre41F_acc_A (C := C₂) (k := k) hk₂ = pre41F_acc_A (C := C₁) (k := k) hk := by
    unfold pre41F_acc_A
    simp only [h.base, h.sp, Agree2.sp1 h, Agree2.cur h, Agree2.ctx h, Agree2.node h, fAddr_same g₁ h,
      gfNodeAddr g₁ h, hf]
  rw [hA] at r₂
  rw [hf, Agree2.sl g₁ h, nodeRecSame g₁ h hjn] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_fErr (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) {s₁ s₂ : Addr} {j : Nat}
    {P₁ P₂ : Memory → Prop} {x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) :
    RunPair C₁ C₂ 0x186e (callView (WJ C₁ s₁ j) (codeOf (.error x))) (callView (WJ C₂ s₂ j) (codeOf (.error x)))
      (AfterMW C₁ (.error x) P₁) (AfterMW C₂ (.error x) P₂) 0x1cbe (viewErr C₁ x) (viewErr C₂ x)
      (Frm C₁) (Frm C₂) := by
  have r₁ := fErr_acc g₁ (s10 := s₁) (j := j) (P := P₁) hx0 hx64
  have r₂ := fErr_acc g₂ (s10 := s₂) (j := j) (P := P₂) hx0 hx64
  have hA : fErr_acc_A (C := C₂) = fErr_acc_A (C := C₁) := by unfold fErr_acc_A; simp only [h.base]
  endF

theorem pair_fOk (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) {k j : Nat} {st2 : DState}
    (hSI₁ : WalkStoresIn C₁.m C₁.a st2) (hSI₂ : WalkStoresIn C₂.m C₂.a st2)
    (hl₁ : loc41 C₁ (k + 1) = loc41 C₁ k) (hl₂ : loc41 C₂ (k + 1) = loc41 C₂ k) :
    RunPair C₁ C₂ 0x186e (callView (WJ C₁ (ofN (fAddr C₁ k)) j) (codeOf (.ok st2)))
      (callView (WJ C₂ (ofN (fAddr C₂ k)) j) (codeOf (.ok st2)))
      (AfterMW C₁ (.ok st2) (LocW C₁ (loc41 C₁ k))) (AfterMW C₂ (.ok st2) (LocW C₂ (loc41 C₂ k)))
      0x180c (V41 C₁ (k + 1)) (V41 C₂ (k + 1)) (M41 C₁ (k + 1) st2) (M41 C₂ (k + 1) st2) := by
  have r₁ := fOk_acc g₁ (k := k) (j := j) hSI₁ hl₁
  have r₂ := fOk_acc g₂ (k := k) (j := j) hSI₂ hl₂
  have hA : fOk_acc_A (C := C₂) = fOk_acc_A (C := C₁) := by
    unfold fOk_acc_A; simp only [h.base]
  endF

theorem pair_exit41 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) {st : DState} :
    RunPair C₁ C₂ 0x180c (V41 C₁ (nd C₁).length) (V41 C₂ (nd C₁).length) (M41 C₁ (nd C₁).length st)
      (M41 C₂ (nd C₁).length st) 0x1878 (V41 C₁ (nd C₁).length) (V41 C₂ (nd C₁).length)
      (M41 C₁ (nd C₁).length st) (M41 C₂ (nd C₁).length st) := by
  have r₁ := exit41R_acc g₁ (st := st)
  have r₂ := exit41R_acc g₂ (st := st)
  rw [Agree2.nd g₁ h] at r₂
  have hA : exit41R_acc_A (C := C₂) = exit41R_acc_A (C := C₁) := by unfold exit41R_acc_A; agrF
  endF

/-! ## One field of pass 1 -/

theorem iter41VPair (hPP : PassPos) (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {k : Nat} (hk : k < (fRecs C₁).length)
    (hv : fieldVariable (fR C₁ k hk) = true) (hJ : PJ41 C₁ C₂ (k + 1)) : PJ41 C₁ C₂ k := by
  intro st hpre hSI₁ hSI₂
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hs := span_ge
  have hkd := h40.kind
  have hkn : k < (nd C₁).length := by rw [← fRecs_len]; exact hk
  obtain ⟨sEl, sEnd, -, he63⟩ := g₁.small hkd
  obtain ⟨hpos, hpe⟩ := hPP C₁ g₁ h40 k (by omega) st hpre
  have hsucc := fPass_succ (c := childOf C₁) (v := (sl C₁).p) (e := endAddr C₁.m C₁.a) hk hpre
  rw [if_pos hv] at hsucc
  have P : RunPair C₁ C₂ 0x180c (V41 C₁ k) (V41 C₂ k) (M41 C₁ k st) (M41 C₂ k st) 0x1826 (V41 C₁ k) (V41 C₂ k)
      (fun mem => Frm C₁ mem ∧ CurF C₁ st mem ∧ LocW C₁ (loc41 C₁ (k + 1)) mem)
      (fun mem => Frm C₂ mem ∧ CurF C₂ st mem ∧ LocW C₂ (loc41 C₂ (k + 1)) mem) := by
    by_cases h0 : fv C₁ k = 0
    · exact pair_vPre0 g₁ g₂ h h40 hk hv h0
    · exact pair_vPre1 g₁ g₂ h h40 hk hv h0
  by_cases hT : endAddr C₁.m C₁.a < st.pos + 4
  · have hv' : verdF C₁ = .error Status.TRUNCATED := by
      unfold verdF
      rw [fields_err (childOf C₁) (nd C₁) (sl C₁).p (stA C₁) Status.TRUNCATED
        (fPass_err (k := k + 1) (by rw [hsucc, if_pos hT]))]
    exact OutcomePair.errF rfl hv' (P.trans (pair_vTr g₁ g₂ h h40 hpe hT))
  · have hpre' : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) ((fRecs C₁).take (k + 1))
        (stA C₁) = .ok { st with pos := st.pos + 4 } := by rw [hsucc, if_neg hT]
    exact OutcomePair.preF (P.trans (pair_vOk g₁ g₂ h h40 hk hpe hT)) (hJ _ hpre' hSI₁ hSI₂)

/-- The child call of a fixed field for the second call. -/
theorem gf_hcall₂ (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat}
    (hk : k < (fRecs C₁).length) (hv : fieldVariable (fR C₁ k hk) = false) {st : DState}
    (hpre₂ : decFixedPass (D C₂.m C₂.a) (childOf C₂) (sl C₂).p (endAddr C₂.m C₂.a) ((fRecs C₂).take k)
      (stA C₂) = .ok st) :
    TopCall C₂.m C₂.a (fR C₁ k hk).node ⟨(sl C₁).p + (fR C₁ k hk).memOffset, (sl C₁).p, formPlace⟩
      (nodeRec (D C₁.m C₁.a) (fR C₁ k hk).node).sszSize st := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hk₂ := gf_k₂ g₁ h h40 hk
  have hc : KidF C₂ (fR C₂ k hk₂).node ⟨(sl C₂).p + (fR C₂ k hk₂).memOffset, (sl C₂).p, formPlace⟩
      (nodeRec (D C₂.m C₂.a) (fR C₂ k hk₂).node).sszSize st :=
    DecCall.fixedField (sl C₂).p (stA C₂) (fieldsAt40 h40₂) k hk₂ (gf_var₂ g₁ h h40 hk hv) st hpre₂
  obtain ⟨hjn, -, -⟩ := fFacts g₁.ent h40.kind hk
  rw [fR_same g₁ h h40 hk₂ hk, Agree2.sl g₁ h, nodeRecSame g₁ h hjn] at hc
  exact hc

theorem iter41FPair (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWriteW) (hKF : KidFit)
    (gp : GoodPair C₁ C₂) (h40 : Is40 C₁) {k : Nat} (hk : k < (fRecs C₁).length)
    (hv : fieldVariable (fR C₁ k hk) = false) (hJ : PJ41 C₁ C₂ (k + 1)) : PJ41 C₁ C₂ k := by
  intro st hpre hSI hSI₂
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hs := span_ge
  have hfa1 := fAddr_succ C₁ k
  have hcall : KidF C₁ (fR C₁ k hk).node ⟨(sl C₁).p + (fR C₁ k hk).memOffset, (sl C₁).p, formPlace⟩
      (nodeRec (D C₁.m C₁.a) (fR C₁ k hk).node).sszSize st :=
    DecCall.fixedField (sl C₁).p (stA C₁) (fieldsAt40 h40) k hk hv st hpre
  obtain ⟨ht, hpos, hfp⟩ := hKF C₁ g₁ _ _ _ _ hcall
  have hsucc := fPass_succ (c := childOf C₁) (v := (sl C₁).p) (e := endAddr C₁.m C₁.a) hk hpre
  rw [if_neg (by rw [hv]; decide)] at hsucc
  have hl0 : ∀ jv ∈ loc41 C₁ k, jv.1 + 8 ≤ 192 := by simp [loc41]
  have hl0' : ∀ jv ∈ loc41 C₂ k, jv.1 + 8 ≤ 192 := by simp [loc41]
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hk₂ := gf_k₂ g₁ h h40 hk
  have hpre₂ := (passSame g₁ h h40 k (by omega)).trans hpre
  have hcall₂ := gf_hcall₂ g₁ g₂ h h40 hk hv hpre₂
  have S := (pair_pre41F g₁ g₂ h h40 hk hv (st := st) rfl rfl rfl).trans
    (selfCallWAnyPair hHR gp at_32a (by omega) (by decide) (by decide) hcall hcall₂
      (fun hw => hKW C₁ g₁ hw _ _ _ _ hcall hSI) (fun hw => hKW C₂ g₂ hw _ _ _ _ hcall₂ hSI₂) ht hpos hfp
      hSI hSI₂ (locW_frame hl0) (locW_frame hl0') rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  rw [childOfAgree g₁ h hcall] at S
  have hfv1 : fv C₁ (k + 1) = fv C₁ k := by
    rw [fv_succ hk, if_neg (fun h => by rw [hv] at h; exact absurd h.2 (by decide))]
  have hloc₁ : loc41 C₁ (k + 1) = loc41 C₁ k := by unfold loc41; rw [hfv1]
  have hloc₂ : loc41 C₂ (k + 1) = loc41 C₂ k := by
    have hfv2 : fv C₂ (k + 1) = fv C₂ k := by rw [fv_same g₁ h h40, fv_same g₁ h h40, hfv1]
    unfold loc41; rw [hfv2]
  rcases hres : childOf C₁ (fR C₁ k hk).node ⟨(sl C₁).p + (fR C₁ k hk).memOffset, (sl C₁).p, formPlace⟩
      (nodeRec (D C₁.m C₁.a) (fR C₁ k hk).node).sszSize st with x | st2
  · -- the child refuses
    rw [hres] at S
    obtain ⟨hx0, hx64⟩ := hEP C₁.m C₁.a _ _ _ st x g₁.ent hcall (by rw [← childOf_eq]; exact hres)
    have hv' : verdF C₁ = .error x := by
      unfold verdF
      rw [fields_err (childOf C₁) (nd C₁) (sl C₁).p (stA C₁) x (fPass_err (k := k + 1) (by rw [hsucc, hres]))]
    exact OutcomePair.errF rfl hv' (S.trans (pair_fErr g₁ g₂ h hx0 hx64))
  · -- the child accepts
    rw [hres] at S
    have hSI2 := g₁.walkCall hcall hSI hres
    have hres₂ : childOf C₂ (fR C₁ k hk).node ⟨(sl C₁).p + (fR C₁ k hk).memOffset, (sl C₁).p, formPlace⟩
        (nodeRec (D C₁.m C₁.a) (fR C₁ k hk).node).sszSize st = .ok st2 := by
      rw [childOfAgree g₁ h hcall]; exact hres
    have hSI2₂ := g₂.walkCall hcall₂ hSI₂ hres₂
    have hpre2 : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) ((fRecs C₁).take (k + 1))
        (stA C₁) = .ok st2 := by rw [hsucc, hres]
    exact OutcomePair.preF (S.trans (pair_fOk g₁ g₂ h hSI2 hSI2₂ hloc₁ hloc₂)) (hJ st2 hpre2 hSI2 hSI2₂)

end

end Ssz.RISCV64.ssz_decode_value.Pub
