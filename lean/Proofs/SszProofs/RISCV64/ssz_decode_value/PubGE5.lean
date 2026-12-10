import SszProofs.RISCV64.ssz_decode_value.PubGE3

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value.PathE
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

section
variable {C₁ C₂ : Call}

def PairDispatch50 (C₁ C₂ : Call) (d : Dispatch50) : Prop :=
  RunPair C₁ C₂ 0x1a12 (V50 C₁) (V50 C₂) (ME C₁) (ME C₂) d.pc (d.regs C₁) (d.regs C₂) (d.mem C₁) (d.mem C₂)

theorem fixedDispatch_same (gp : GoodPair C₁ C₂)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) : fixedDispatch C₂ = fixedDispatch C₁ := by
  unfold fixedDispatch
  rw [Agree2.scope gp.g₁ gp.agree, Agree2.en gp.g₁ gp.agree hs, Agree2.nd gp.g₁ gp.agree, Agree2.cnt gp.g₁ gp.agree hs]

theorem variableDispatch_same (gp : GoodPair C₁ C₂) : variableDispatch C₂ = variableDispatch C₁ := by
  unfold variableDispatch
  rw [varTable_same gp, Agree2.nd gp.g₁ gp.agree, Agree2.scope gp.g₁ gp.agree]

theorem pair_pre50 (gp : GoodPair C₁ C₂) (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) :
    RunPair C₁ C₂ 0x1668 (V30 C₁) (V30 C₂) (ME C₁) (ME C₂) 0x1a12 (V50 C₁) (V50 C₂) (ME C₁) (ME C₂) := by
  have g := gp.g₁
  have h := gp.agree
  have hs₂ : (nd C₂).kind = kindVector ∨ (nd C₂).kind = kindList := by rw [Agree2.nd g h]; exact hs
  have r₁ := pre50_acc g hs
  have r₂ := pre50_acc gp.g₂ hs₂
  have ea : pre50_acc_A (C := C₂) = pre50_acc_A (C := C₁) := by
    unfold pre50_acc_A
    simp only [h.base, Agree2.ctx h, Agree2.node h, Agree2.nodeIndex g h, Agree2.nd g h, Agree2.nodeAddr g h]
  rw [ea] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_fixedDispatch (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) (hes : (en C₁).sszSize ≠ 0) :
    PairDispatch50 C₁ C₂ (fixedDispatch C₁) := by
  have g := gp.g₁
  have h := gp.agree
  have h30₂ := (Agree2.is30 g h).mpr h30
  have hs₂ : (nd C₂).kind = kindVector ∨ (nd C₂).kind = kindList := by rw [Agree2.nd g h]; exact hs
  have hes₂ : (en C₂).sszSize ≠ 0 := by rw [Agree2.en g h hs]; exact hes
  have r₁ := fixDispatch_acc g h30 hs hes
  have r₂ := fixDispatch_acc gp.g₂ h30₂ hs₂ hes₂
  have ea : fixDispatch_acc_A (C := C₂) = fixDispatch_acc_A (C := C₁) := by
    unfold fixDispatch_acc_A
    simp only [h.base, Agree2.ctx h, Agree2.node h, Agree2.nodeIndex g h, Agree2.nodeAddr g h,
      Agree2.scope g h, Agree2.en g h hs, Agree2.nd g h, Agree2.cnt g h hs]
  rw [ea, fixedDispatch_same gp hs] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_vec60Dispatch (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hv : (nd C₁).kind = kindVector) (hes : (en C₁).sszSize = 0) :
    PairDispatch50 C₁ C₂ (variableDispatch C₁) := by
  have g := gp.g₁
  have h := gp.agree
  have h30₂ := (Agree2.is30 g h).mpr h30
  have hv₂ : (nd C₂).kind = kindVector := by rw [Agree2.nd g h]; exact hv
  have hes₂ : (en C₂).sszSize = 0 := by rw [Agree2.en g h (.inl hv)]; exact hes
  have r₁ := vec60Dispatch_acc g h30 hv hes
  have r₂ := vec60Dispatch_acc gp.g₂ h30₂ hv₂ hes₂
  have ea : vec60Dispatch_acc_A (C := C₂) = vec60Dispatch_acc_A (C := C₁) := by
    unfold vec60Dispatch_acc_A
    simp only [h.base, Agree2.ctx h, Agree2.cur h, Agree2.node h, Agree2.nodeIndex g h, Agree2.nodeAddr g h,
      Agree2.scope g h, Agree2.nd g h, Agree2.pos g h, Agree2.endAddr g h]
    by_cases h210 : scope C₁.m C₁.a / 4 < (nd C₁).length
    · simp only [if_pos h210]
    · simp only [if_neg h210]
      by_cases h202 : endAddr C₁.m C₁.a - pos C₁.m C₁.a < 4 * (nd C₁).length
      · simp only [if_pos h202]
      · simp only [if_neg h202]
        have hp := (PathE.Good.vecLenE g hv).1
        rw [agr_readLE g h (le_refl _) (by omega)]
  rw [ea, variableDispatch_same gp] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_list62Dispatch (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hl : (nd C₁).kind = kindList) (hes : (en C₁).sszSize = 0) :
    PairDispatch50 C₁ C₂ (variableDispatch C₁) := by
  have g := gp.g₁
  have h := gp.agree
  have h30₂ := (Agree2.is30 g h).mpr h30
  have hl₂ : (nd C₂).kind = kindList := by rw [Agree2.nd g h]; exact hl
  have hes₂ : (en C₂).sszSize = 0 := by rw [Agree2.en g h (.inr hl)]; exact hes
  have r₁ := list62Dispatch_acc g h30 hl hes
  have r₂ := list62Dispatch_acc gp.g₂ h30₂ hl₂ hes₂
  have ea : list62Dispatch_acc_A (C := C₂) = list62Dispatch_acc_A (C := C₁) := by
    unfold list62Dispatch_acc_A
    simp only [h.base, Agree2.ctx h, Agree2.cur h, Agree2.node h, Agree2.nodeIndex g h, Agree2.nodeAddr g h,
      Agree2.scope g h, Agree2.nd g h, Agree2.pos g h, Agree2.endAddr g h]
    by_cases h0 : scope C₁.m C₁.a = 0
    · simp only [if_pos h0]
    · simp only [if_neg h0]
      by_cases h210 : scope C₁.m C₁.a < 4
      · simp only [if_pos h210]
      · simp only [if_neg h210]
        by_cases h202 : endAddr C₁.m C₁.a < pos C₁.m C₁.a + 4
        · simp only [if_pos h202]
        · simp only [if_neg h202]
          rw [agr_readLE g h (le_refl _) (by omega)]
  rw [ea, variableDispatch_same gp] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

end

end Ssz.RISCV64.ssz_decode_value.Pub
