import SszProofs.RISCV64.ssz_decode_value.PubGF6

/-! Group F for two calls, part 7: pass 1 (labels 40 and 41). The blocks as `RunPair`s, one field
of pass 1 for two calls (`iter41VPair`, `iter41FPair` with the self call by `selfCallWAnyPair`),
the loop by induction (`loop41Pair`) and label 40 up to the state after pass 1 (`out40Pair_of`).

`PJ41 C₁ C₂ k`: from 0x180c after `k` fields, in every accepted state of the walk (the same for both
calls) whose stores lie in the value region of both calls, the outcome of label 40 for both calls
(the verdict is that of `C₁`; `Agree2.verdF` makes it that of `C₂`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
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

/-- Pass 1 at 0x180c after `k` fields, for both calls. -/
def PJ41 (C₁ C₂ : Call) (k : Nat) : Prop :=
  ∀ st, decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) ((fRecs C₁).take k) (stA C₁) = .ok st →
    WalkStoresIn C₁.m C₁.a st → WalkStoresIn C₂.m C₂.a st →
    OutcomePair C₁ C₂ 0x180c (V41 C₁ k) (V41 C₂ k) (M41 C₁ k st) (M41 C₂ k st) (verdF C₁) (verdF C₁)

/-! ## The record `k` of both calls -/

theorem gf_k₂ (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat} (hk : k < (fRecs C₁).length) :
    k < (fRecs C₂).length := by rw [fRecs_same g h h40]; exact hk

theorem gf_var₂ (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat} (hk : k < (fRecs C₁).length)
    {b : Bool} (hv : fieldVariable (fR C₁ k hk) = b) : fieldVariable (fR C₂ k (gf_k₂ g h h40 hk)) = b := by
  rw [fR_same g h h40 (gf_k₂ g h h40 hk) hk]; exact hv

/-! ## The blocks as runs of both calls -/

theorem pair_head40 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) :
    RunPair C₁ C₂ 0x17e8 (V40 C₁) (V40 C₂) (fun mem => Frm C₁ mem ∧ CurF C₁ (stA C₁) mem ∧ LocW C₁ [] mem)
      (fun mem => Frm C₂ mem ∧ CurF C₂ (stA C₂) mem ∧ LocW C₂ [] mem) 0x180c (V41 C₁ 0) (V41 C₂ 0)
      (M41 C₁ 0 (stA C₁)) (M41 C₂ 0 (stA C₂)) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have r₁ := head40C_acc g₁ h40
  have r₂ := head40C_acc g₂ h40₂
  have hA : head40C_acc_A (C := C₂) = head40C_acc_A (C := C₁) := by unfold head40C_acc_A; agrF
  endF

theorem pair_vPre0 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat}
    (hk : k < (fRecs C₁).length) (hv : fieldVariable (fR C₁ k hk) = true) (hfv0 : fv C₁ k = 0) {st : DState} :
    RunPair C₁ C₂ 0x180c (V41 C₁ k) (V41 C₂ k) (M41 C₁ k st) (M41 C₂ k st) 0x1826 (V41 C₁ k) (V41 C₂ k)
      (fun mem => Frm C₁ mem ∧ CurF C₁ st mem ∧ LocW C₁ (loc41 C₁ (k + 1)) mem)
      (fun mem => Frm C₂ mem ∧ CurF C₂ st mem ∧ LocW C₂ (loc41 C₂ (k + 1)) mem) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hk₂ := gf_k₂ g₁ h h40 hk
  have r₁ := vPre0_acc g₁ h40 hk hv hfv0 (st := st)
  have r₂ := vPre0_acc g₂ h40₂ hk₂ (gf_var₂ g₁ h h40 hk hv) (by rw [fv_same g₁ h h40]; exact hfv0) (st := st)
  have hA : vPre0_acc_A (C := C₂) (k := k) = vPre0_acc_A (C := C₁) (k := k) := by unfold vPre0_acc_A; agrF
  endF

theorem pair_vPre1 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat}
    (hk : k < (fRecs C₁).length) (hv : fieldVariable (fR C₁ k hk) = true) (hfv0 : fv C₁ k ≠ 0) {st : DState} :
    RunPair C₁ C₂ 0x180c (V41 C₁ k) (V41 C₂ k) (M41 C₁ k st) (M41 C₂ k st) 0x1826 (V41 C₁ k) (V41 C₂ k)
      (fun mem => Frm C₁ mem ∧ CurF C₁ st mem ∧ LocW C₁ (loc41 C₁ (k + 1)) mem)
      (fun mem => Frm C₂ mem ∧ CurF C₂ st mem ∧ LocW C₂ (loc41 C₂ (k + 1)) mem) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hk₂ := gf_k₂ g₁ h h40 hk
  have r₁ := vPre1_acc g₁ h40 hk hv hfv0 (st := st)
  have r₂ := vPre1_acc g₂ h40₂ hk₂ (gf_var₂ g₁ h h40 hk hv) (by rw [fv_same g₁ h h40]; exact hfv0) (st := st)
  have hA : vPre1_acc_A (C := C₂) (k := k) = vPre1_acc_A (C := C₁) (k := k) := by unfold vPre1_acc_A; agrF
  endF

theorem pair_vTr (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat} {st : DState}
    (hpe : st.pos ≤ endAddr C₁.m C₁.a) (hT : endAddr C₁.m C₁.a < st.pos + 4) :
    RunPair C₁ C₂ 0x1826 (V41 C₁ k) (V41 C₂ k)
      (fun mem => Frm C₁ mem ∧ CurF C₁ st mem ∧ LocW C₁ (loc41 C₁ (k + 1)) mem)
      (fun mem => Frm C₂ mem ∧ CurF C₂ st mem ∧ LocW C₂ (loc41 C₂ (k + 1)) mem)
      0x1cbe (viewErr C₁ Status.TRUNCATED) (viewErr C₂ Status.TRUNCATED) (Frm C₁) (Frm C₂) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hpe₂ : st.pos ≤ endAddr C₂.m C₂.a := by rw [Agree2.endAddr g₁ h]; exact hpe
  have hT₂ : endAddr C₂.m C₂.a < st.pos + 4 := by rw [Agree2.endAddr g₁ h]; exact hT
  have r₁ := vTr_acc g₁ h40 hpe hT (k := k)
  have r₂ := vTr_acc g₂ h40₂ hpe₂ hT₂ (k := k)
  have hA : vTr_acc_A (C := C₂) = vTr_acc_A (C := C₁) := by unfold vTr_acc_A; agrF
  endF

theorem pair_vOk (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat}
    (hk : k < (fRecs C₁).length) {st : DState}
    (hpe : st.pos ≤ endAddr C₁.m C₁.a) (hT : ¬endAddr C₁.m C₁.a < st.pos + 4) :
    RunPair C₁ C₂ 0x1826 (V41 C₁ k) (V41 C₂ k)
      (fun mem => Frm C₁ mem ∧ CurF C₁ st mem ∧ LocW C₁ (loc41 C₁ (k + 1)) mem)
      (fun mem => Frm C₂ mem ∧ CurF C₂ st mem ∧ LocW C₂ (loc41 C₂ (k + 1)) mem)
      0x180c (V41 C₁ (k + 1)) (V41 C₂ (k + 1)) (M41 C₁ (k + 1) { st with pos := st.pos + 4 })
      (M41 C₂ (k + 1) { st with pos := st.pos + 4 }) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hk₂ := gf_k₂ g₁ h h40 hk
  have hpe₂ : st.pos ≤ endAddr C₂.m C₂.a := by rw [Agree2.endAddr g₁ h]; exact hpe
  have hT₂ : ¬endAddr C₂.m C₂.a < st.pos + 4 := by rw [Agree2.endAddr g₁ h]; exact hT
  have r₁ := vOk_acc g₁ h40 hk hpe hT
  have r₂ := vOk_acc g₂ h40₂ hk₂ hpe₂ hT₂
  have hA : vOk_acc_A (C := C₂) = vOk_acc_A (C := C₁) := by unfold vOk_acc_A; agrF
  endF

end

end Ssz.RISCV64.ssz_decode_value.Pub
