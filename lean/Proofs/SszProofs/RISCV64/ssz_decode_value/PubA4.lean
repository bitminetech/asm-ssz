import SszProofs.RISCV64.ssz_decode_value.PubA3b
import SszProofs.RISCV64.ssz_decode_value.PubA2

/-! The head, the two tails and LEAVE for two calls (P0): `headPair`, `tail280Pair`, `tail288Pair`,
`leaveDone'`. The access lists are the extracted explicit lists (`headC_acc_A`, `tail280_acc_A`,
`tail288_nn_acc_A`, `tail288_nm_acc_A`, `tail288_nw_acc_A`); they depend only on the load base, `sp`
and the arguments, and on `vP C`, which is the slot's `p`. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000

section
variable {C₁ C₂ : Call}

theorem Agree2.sp0 (h : Agree2 C₁ C₂) : sp0 C₂ = sp0 C₁ := h.sp

theorem Agree2.sp1 (h : Agree2 C₁ C₂) : sp1 C₂ = sp1 C₁ := by unfold Ssz.RISCV64.ssz_decode_value.sp1; rw [h.sp]

theorem Agree2.cur (h : Agree2 C₁ C₂) : cur C₂ = cur C₁ := by unfold Ssz.RISCV64.ssz_decode_value.cur; rw [h.a]; rfl

theorem Agree2.vP (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) : vP C₂ = vP C₁ := by
  rw [g₂.vPEq, g₁.vPEq]
  have := Agree2.sl g₁ h
  unfold Ssz.RISCV64.ssz_decode_value.sl at this
  rw [this]

theorem Agree2.ctxWrite (g : Good C₁) (h : Agree2 C₁ C₂) :
    ctxWrite C₂.m C₂.a.ctx = ctxWrite C₁.m C₁.a.ctx := by
  have hx := g.ent.1
  have hcx : C₁.a.ctx + 64 ≤ 2 ^ 64 := hx.2.2.1
  have hxb := sameBytes_of_agree (m := C₁.m) (m' := C₂.m) (fun p hp => h.mem p (Or.inr (Or.inl hp))) (by omega)
  rw [h.a]
  exact u64_in hxb 16 (by omega)

/-- ENTER and the setup, for two calls. -/
theorem headPair' (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) :
    RunPair C₁ C₂ 0x1540 (viewIn C₁) (viewIn C₂) (fun mem => mem = C₁.e.cpu.mem) (fun mem => mem = C₂.e.cpu.mem)
      0x1582 (view0 C₁) (view0 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (st0 C₁) mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ (st0 C₂) mem) := by
  have r₁ := (headC_acc g₁)
  have r₂ := (headC_acc g₂)
  have hA : headC_acc_A (C := C₂) = headC_acc_A (C := C₁) := by
    unfold headC_acc_A
    simp only [Agree2.sp0 h, Agree2.sp1 h, h.base, h.ctx, h.node, h.slot, h.cursor, h.desc]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem tail280Pair' (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (c : Nat) :
    RunPair C₁ C₂ 0x1cbe (viewErr C₁ c) (viewErr C₂ c) (Frm C₁) (Frm C₂) 0x1cca (viewEnd C₁ c) (viewEnd C₂ c)
      (Rst C₁) (Rst C₂) := by
  have r₁ := (tail280_acc g₁ c)
  have r₂ := (tail280_acc g₂ c)
  have hA : tail280_acc_A (C := C₂) = tail280_acc_A (C := C₁) := by
    unfold tail280_acc_A
    simp only [Agree2.sp1 h, Agree2.cur h, h.base]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem tail288Pair' (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (st : DState) (hs : SizeOk C₁ st)
    (hs₂ : SizeOk C₂ st) :
    RunPair C₁ C₂ 0x1c62 (viewOk C₁) (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ st mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ st mem) 0x1cca (viewEnd C₁ 0) (viewEnd C₂ 0)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (finOf C₁ st) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (finOf C₂ st) mem) := by
  have hsl : (slotRef C₂.m C₂.a).form = (slotRef C₁.m C₁.a).form := by
    have := Agree2.sl g₁ h; unfold Ssz.RISCV64.ssz_decode_value.sl at this; rw [this]
  have hcw := Agree2.ctxWrite g₁ h
  by_cases hn : (slotRef C₁.m C₁.a).form = formNested
  · have hn₂ : (slotRef C₂.m C₂.a).form = formNested := by rw [hsl]; exact hn
    rcases g₁.ctxW01 with h0 | h1
    · have h0₂ : ctxWrite C₂.m C₂.a.ctx = 0 := by rw [hcw]; exact h0
      have r₁ := tail288_nm_acc g₁ st hs hn h0
      have r₂ := tail288_nm_acc g₂ st hs₂ hn₂ h0₂
      have hA : tail288_nm_acc_A (C := C₂) = tail288_nm_acc_A (C := C₁) := by
        unfold tail288_nm_acc_A
        simp only [Agree2.sp1 h, h.base, h.ctx, h.node, h.slot, h.cursor, h.desc]
      rw [hA] at r₂
      exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2
    · have h1₂ : ctxWrite C₂.m C₂.a.ctx = 1 := by rw [hcw]; exact h1
      have r₁ := tail288_nw_acc g₁ st hs hn h1
      have r₂ := tail288_nw_acc g₂ st hs₂ hn₂ h1₂
      have hA : tail288_nw_acc_A (C := C₂) = tail288_nw_acc_A (C := C₁) := by
        unfold tail288_nw_acc_A
        simp only [Agree2.sp1 h, h.base, h.ctx, h.node, h.slot, h.cursor, h.desc, Agree2.cur h, Agree2.vP g₁ g₂ h]
      rw [hA] at r₂
      exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2
  · have hn₂ : ¬(slotRef C₂.m C₂.a).form = formNested := by rw [hsl]; exact hn
    have r₁ := tail288_nn_acc g₁ st hs hn
    have r₂ := tail288_nn_acc g₂ st hs₂ hn₂
    have hA : tail288_nn_acc_A (C := C₂) = tail288_nn_acc_A (C := C₁) := by
      unfold tail288_nn_acc_A
      simp only [Agree2.sp1 h, h.base]
    rw [hA] at r₂
    exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

end

end Ssz.RISCV64.ssz_decode_value.Pub
