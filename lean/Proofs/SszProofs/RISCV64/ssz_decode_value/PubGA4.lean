import SszProofs.RISCV64.ssz_decode_value.PubGA3

/-! Group A for two calls, part 4: the leaf blocks and the copy for two calls. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

set_option hygiene false in
local macro "agrA" : tactic =>
  `(tactic| (simp only [h.base, agr_node h, agr_ctx h, Agree2.cur h, Agree2.st0 g₁ h hp, Agree2.nd g₁ h]))

set_option hygiene false in
local macro "endP" : tactic =>
  `(tactic| (rw [hA] at r₂; exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2))

section
variable {C₁ C₂ : Call}

/-! ## Bytes of the encoding agree -/

theorem agr_byte (g : Good C₁) (h : Agree2 C₁ C₂) {x : Nat} (h1 : pos C₁.m C₁.a ≤ x)
    (h2 : x < endAddr C₁.m C₁.a) : C₂.m (ofN x) = C₁.m (ofN x) := by
  obtain ⟨_, _, hend⟩ := g.encFacts
  have hW : Ssz.Layout.Within (pos C₁.m C₁.a) (endAddr C₁.m C₁.a - pos C₁.m C₁.a) (ofN x) := by
    unfold Ssz.Layout.Within; rw [toNat_ofN_small (by omega)]; omega
  exact h.mem _ (Or.inr (Or.inr (Or.inr (Or.inr hW))))

theorem agr_byteAt (g : Good C₁) (h : Agree2 C₁ C₂) {x : Nat} (h1 : pos C₁.m C₁.a ≤ x)
    (h2 : x < endAddr C₁.m C₁.a) : byteAt C₂.m x = byteAt C₁.m x := by
  unfold byteAt
  rw [show addr x = ofN x from rfl, agr_byte g h h1 h2]

theorem agr_bytesAt (g : Good C₁) (h : Agree2 C₁ C₂) {a n : Nat} (h1 : pos C₁.m C₁.a ≤ a)
    (h2 : a + n ≤ endAddr C₁.m C₁.a) : bytesAt C₂.m a n = bytesAt C₁.m a n := by
  unfold bytesAt
  have : (List.range n).map (fun i => byteAt C₂.m (a + i)) = (List.range n).map (fun i => byteAt C₁.m (a + i)) :=
    List.map_congr_left fun i hi => agr_byteAt g h (by omega) (by have := List.mem_range.mp hi; omega)
  rw [this]

theorem agr_stL (g : Good C₁) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hE : (st0 C₁).pos + (nd C₁).sszSize ≤ endAddr C₁.m C₁.a) :
    stL C₂ = stL C₁ := by
  have hb : bytesAt C₂.m (st0 C₁).pos (nd C₁).sszSize = bytesAt C₁.m (st0 C₁).pos (nd C₁).sszSize :=
    agr_bytesAt g h (le_refl _) hE
  unfold stL
  rw [Agree2.st0 g h hp, Agree2.nd g h, Agree2.sl g h, hb]

theorem agr_padV (g : Good C₁) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hs : (nd C₁).sszSize ≠ 0)
    (hPS : (st0 C₁).pos + (nd C₁).sszSize ≤ endAddr C₁.m C₁.a) : padV C₂ = padV C₁ := by
  unfold padV
  rw [Agree2.st0 g h hp, Agree2.nd g h,
    agr_byte g h (x := (st0 C₁).pos + (nd C₁).sszSize - 1) (by have : (st0 C₁).pos = pos C₁.m C₁.a := rfl; omega)
      (by omega)]

/-! ## The leaf blocks -/

theorem pair_leafScope (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace)
    (h1 : scope C₁.m C₁.a ≠ (nd C₁).sszSize) :
    RunPair C₁ C₂ 0x15b0 (V3 C₁) (V3 C₂) (M0 C₁) (M0 C₂) 0x1cbe (viewErr C₁ 2) (viewErr C₂ 2) (Frm C₁) (Frm C₂) := by
  have h1₂ : scope C₂.m C₂.a ≠ (nd C₂).sszSize := by rw [Agree2.scope g₁ h, Agree2.nd g₁ h]; exact h1
  have r₁ := leafScope_acc g₁ h1
  have r₂ := leafScope_acc g₂ h1₂
  have hA : leafScope_acc_A (C := C₂) = leafScope_acc_A (C := C₁) := by unfold leafScope_acc_A; agrA
  endP

theorem pair_leafPre (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace)
    (h1 : scope C₁.m C₁.a = (nd C₁).sszSize) :
    RunPair C₁ C₂ 0x15b0 (V3 C₁) (V3 C₂) (M0 C₁) (M0 C₂) 0x15c0 (W2 C₁) (W2 C₂) (M0 C₁) (M0 C₂) := by
  have h1₂ : scope C₂.m C₂.a = (nd C₂).sszSize := by rw [Agree2.scope g₁ h, Agree2.nd g₁ h]; exact h1
  have r₁ := leafPre_acc g₁ h1
  have r₂ := leafPre_acc g₂ h1₂
  have hA : leafPre_acc_A (C := C₂) = leafPre_acc_A (C := C₁) := by unfold leafPre_acc_A; agrA
  endP

theorem pair_leafTrunc (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace)
    (h2 : endAddr C₁.m C₁.a < (st0 C₁).pos + (nd C₁).sszSize) :
    RunPair C₁ C₂ 0x15c0 (W2 C₁) (W2 C₂) (M0 C₁) (M0 C₂) 0x1cbe (viewErr C₁ 5) (viewErr C₂ 5) (Frm C₁) (Frm C₂) := by
  have h2₂ : endAddr C₂.m C₂.a < (st0 C₂).pos + (nd C₂).sszSize := by
    rw [Agree2.endAddr g₁ h, Agree2.st0 g₁ h hp, Agree2.nd g₁ h]; exact h2
  have r₁ := leafTrunc_acc g₁ h2
  have r₂ := leafTrunc_acc g₂ h2₂
  have hA : leafTrunc_acc_A (C := C₂) = leafTrunc_acc_A (C := C₁) := by unfold leafTrunc_acc_A; agrA
  endP

theorem pair_leafPre2 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace)
    (h2 : ¬endAddr C₁.m C₁.a < (st0 C₁).pos + (nd C₁).sszSize) :
    RunPair C₁ C₂ 0x15c0 (W2 C₁) (W2 C₂) (M0 C₁) (M0 C₂) 0x15ca (W4 C₁) (W4 C₂) (M0 C₁) (M0 C₂) := by
  have h2₂ : ¬endAddr C₂.m C₂.a < (st0 C₂).pos + (nd C₂).sszSize := by
    rw [Agree2.endAddr g₁ h, Agree2.st0 g₁ h hp, Agree2.nd g₁ h]; exact h2
  have r₁ := leafPre2_acc g₁ h2
  have r₂ := leafPre2_acc g₂ h2₂
  have hA : leafPre2_acc_A (C := C₂) = leafPre2_acc_A (C := C₁) := by unfold leafPre2_acc_A; agrA
  endP

theorem pair_boolBad (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hb : (nd C₁).kind = kindBoolean)
    (hs : (nd C₁).sszSize ≠ 0) (hPS : (st0 C₁).pos + (nd C₁).sszSize ≤ endAddr C₁.m C₁.a)
    (h3 : 1 < (byteAt C₁.m (st0 C₁).pos).toNat) :
    RunPair C₁ C₂ 0x15ca (W4 C₁) (W4 C₂) (M0 C₁) (M0 C₂) 0x1cbe (viewErr C₁ 16) (viewErr C₂ 16) (Frm C₁) (Frm C₂) := by
  have hb₂ : (nd C₂).kind = kindBoolean := by rw [Agree2.nd g₁ h]; exact hb
  have hs₂ : (nd C₂).sszSize ≠ 0 := by rw [Agree2.nd g₁ h]; exact hs
  have hPS₂ : (st0 C₂).pos + (nd C₂).sszSize ≤ endAddr C₂.m C₂.a := by
    rw [Agree2.endAddr g₁ h, Agree2.st0 g₁ h hp, Agree2.nd g₁ h]; exact hPS
  have h3₂ : 1 < (byteAt C₂.m (st0 C₂).pos).toNat := by
    rw [Agree2.st0 g₁ h hp, agr_byteAt g₁ h (x := (st0 C₁).pos) (le_refl _) (by omega)]; exact h3
  have r₁ := boolBad_acc g₁ hb hs hPS h3
  have r₂ := boolBad_acc g₂ hb₂ hs₂ hPS₂ h3₂
  have hA : boolBad_acc_A (C := C₂) = boolBad_acc_A (C := C₁) := by unfold boolBad_acc_A; agrA
  endP

theorem pair_boolOk (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hb : (nd C₁).kind = kindBoolean)
    (hs : (nd C₁).sszSize ≠ 0) (hPS : (st0 C₁).pos + (nd C₁).sszSize ≤ endAddr C₁.m C₁.a)
    (h3 : ¬1 < (byteAt C₁.m (st0 C₁).pos).toNat) :
    RunPair C₁ C₂ 0x15ca (W4 C₁) (W4 C₂) (M0 C₁) (M0 C₂) 0x15f8 (VC C₁) (VC C₂) (M0 C₁) (M0 C₂) := by
  have hb₂ : (nd C₂).kind = kindBoolean := by rw [Agree2.nd g₁ h]; exact hb
  have hs₂ : (nd C₂).sszSize ≠ 0 := by rw [Agree2.nd g₁ h]; exact hs
  have hPS₂ : (st0 C₂).pos + (nd C₂).sszSize ≤ endAddr C₂.m C₂.a := by
    rw [Agree2.endAddr g₁ h, Agree2.st0 g₁ h hp, Agree2.nd g₁ h]; exact hPS
  have h3₂ : ¬1 < (byteAt C₂.m (st0 C₂).pos).toNat := by
    rw [Agree2.st0 g₁ h hp, agr_byteAt g₁ h (x := (st0 C₁).pos) (le_refl _) (by omega)]; exact h3
  have r₁ := boolOk_acc g₁ hb hs hPS h3
  have r₂ := boolOk_acc g₂ hb₂ hs₂ hPS₂ h3₂
  have hA : boolOk_acc_A (C := C₂) = boolOk_acc_A (C := C₁) := by unfold boolOk_acc_A; agrA
  endP

theorem pair_notBool (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hb : (nd C₁).kind ≠ kindBoolean) :
    RunPair C₁ C₂ 0x15ca (W4 C₁) (W4 C₂) (M0 C₁) (M0 C₂) 0x15dc (W5 C₁) (W5 C₂) (M0 C₁) (M0 C₂) := by
  have hb₂ : (nd C₂).kind ≠ kindBoolean := by rw [Agree2.nd g₁ h]; exact hb
  have r₁ := notBool_acc g₁ hb
  have r₂ := notBool_acc g₂ hb₂
  have hA : notBool_acc_A (C := C₂) = notBool_acc_A (C := C₁) := by unfold notBool_acc_A; agrA
  endP

theorem pair_notBV (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hbv : (nd C₁).kind ≠ kindBitVector) :
    RunPair C₁ C₂ 0x15dc (W5 C₁) (W5 C₂) (M0 C₁) (M0 C₂) 0x15f8 (VC C₁) (VC C₂) (M0 C₁) (M0 C₂) := by
  have hbv₂ : (nd C₂).kind ≠ kindBitVector := by rw [Agree2.nd g₁ h]; exact hbv
  have r₁ := notBV_acc g₁ hbv
  have r₂ := notBV_acc g₂ hbv₂
  have hA : notBV_acc_A (C := C₂) = notBV_acc_A (C := C₁) := by unfold notBV_acc_A; agrA
  endP

theorem pair_bvPre (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hbv : (nd C₁).kind = kindBitVector) :
    RunPair C₁ C₂ 0x15dc (W5 C₁) (W5 C₂) (M0 C₁) (M0 C₂) 0x15e8 (W6 C₁) (W6 C₂) (M0 C₁) (M0 C₂) := by
  have hbv₂ : (nd C₂).kind = kindBitVector := by rw [Agree2.nd g₁ h]; exact hbv
  have r₁ := bvPre_acc g₁ hbv
  have r₂ := bvPre_acc g₂ hbv₂
  have hA : bvPre_acc_A (C := C₂) = bvPre_acc_A (C := C₁) := by unfold bvPre_acc_A; agrA
  endP

theorem pair_bvZero (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (h4 : (nd C₁).length % 8 = 0) :
    RunPair C₁ C₂ 0x15e8 (W6 C₁) (W6 C₂) (M0 C₁) (M0 C₂) 0x15f8 (VC C₁) (VC C₂) (M0 C₁) (M0 C₂) := by
  have h4₂ : (nd C₂).length % 8 = 0 := by rw [Agree2.nd g₁ h]; exact h4
  have r₁ := bvZero_acc g₁ h4
  have r₂ := bvZero_acc g₂ h4₂
  have hA : bvZero_acc_A (C := C₂) = bvZero_acc_A (C := C₁) := by unfold bvZero_acc_A; agrA
  endP

theorem pair_bvTail (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hs : (nd C₁).sszSize ≠ 0)
    (hPS : (st0 C₁).pos + (nd C₁).sszSize ≤ endAddr C₁.m C₁.a) (h4 : (nd C₁).length % 8 ≠ 0) :
    RunPair C₁ C₂ 0x15e8 (W6 C₁) (W6 C₂) (M0 C₁) (M0 C₂) 0x15f4 (W7 C₁) (W7 C₂) (M0 C₁) (M0 C₂) := by
  have hs₂ : (nd C₂).sszSize ≠ 0 := by rw [Agree2.nd g₁ h]; exact hs
  have hPS₂ : (st0 C₂).pos + (nd C₂).sszSize ≤ endAddr C₂.m C₂.a := by
    rw [Agree2.endAddr g₁ h, Agree2.st0 g₁ h hp, Agree2.nd g₁ h]; exact hPS
  have h4₂ : (nd C₂).length % 8 ≠ 0 := by rw [Agree2.nd g₁ h]; exact h4
  have r₁ := bvTail_acc g₁ hs hPS h4
  have r₂ := bvTail_acc g₂ hs₂ hPS₂ h4₂
  have hA : bvTail_acc_A (C := C₂) = bvTail_acc_A (C := C₁) := by unfold bvTail_acc_A; agrA
  endP

theorem pair_bvBad (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hs : (nd C₁).sszSize ≠ 0)
    (hPS : (st0 C₁).pos + (nd C₁).sszSize ≤ endAddr C₁.m C₁.a) (h5 : padV C₁ ≠ 0) :
    RunPair C₁ C₂ 0x15f4 (W7 C₁) (W7 C₂) (M0 C₁) (M0 C₂) 0x1cbe (viewErr C₁ 15) (viewErr C₂ 15) (Frm C₁) (Frm C₂) := by
  have h5₂ : padV C₂ ≠ 0 := by rw [agr_padV g₁ h hp hs hPS]; exact h5
  have r₁ := bvBad_acc g₁ h5
  have r₂ := bvBad_acc g₂ h5₂
  have hA : bvBad_acc_A (C := C₂) = bvBad_acc_A (C := C₁) := by unfold bvBad_acc_A; agrA
  endP

theorem pair_bvOk (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hs : (nd C₁).sszSize ≠ 0)
    (hPS : (st0 C₁).pos + (nd C₁).sszSize ≤ endAddr C₁.m C₁.a) (h5 : padV C₁ = 0) :
    RunPair C₁ C₂ 0x15f4 (W7 C₁) (W7 C₂) (M0 C₁) (M0 C₂) 0x15f8 (VC C₁) (VC C₂) (M0 C₁) (M0 C₂) := by
  have h5₂ : padV C₂ = 0 := by rw [agr_padV g₁ h hp hs hPS]; exact h5
  have r₁ := bvOk_acc g₁ h5
  have r₂ := bvOk_acc g₂ h5₂
  have hA : bvOk_acc_A (C := C₂) = bvOk_acc_A (C := C₁) := by unfold bvOk_acc_A; agrA
  endP

end

end Ssz.RISCV64.ssz_decode_value.Pub
