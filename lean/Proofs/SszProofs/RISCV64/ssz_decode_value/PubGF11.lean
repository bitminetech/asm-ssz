import SszProofs.RISCV64.ssz_decode_value.PubGF10

/-! Group F for two calls, part 11: label 47 (the span checks) for two calls: the blocks as `RunPair`s,
one check (`step47NPair`, `step47JPair`), the loop by induction (`loop47Pair`) and `PRest47` from
label 49 (`rest47Pair`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall FieldsAt fields_err fields_eq)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)
open Ssz.Proofs.Reference.Frame

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

set_option hygiene false in
local macro "endF" : tactic =>
  `(tactic| (rw [hA] at r₂; exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2))

section
variable {C₁ C₂ : Call}

/-- Label 47 at 0x18bc with s10 = record `i`, the variable field number `k`, the checks of the first
`k` spans passed, for both calls. -/
def PJ47 (C₁ C₂ : Call) (st1 : DState) (k i : Nat) : Prop :=
  checkSpans (spF C₁) = checkSpans ((spF C₁).drop k) →
    OutcomePair C₁ C₂ 0x18bc (V41 C₁ i) (V41 C₂ i) (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1)
      (rest47 C₁ st1) (rest47 C₁ st1)

theorem gf_u32R (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {i : Nat} (hi : i < (fRecs C₁).length)
    (hi₂ : i < (fRecs C₂).length) (hq : pos C₁.m C₁.a + (fR C₁ i hi).sszOffset + 4 ≤ endAddr C₁.m C₁.a) :
    u32At C₂.m (pos C₂.m C₂.a + (fR C₂ i hi₂).sszOffset) = u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) := by
  rw [Agree2.pos g h, fR_same g h h40 hi₂ hi]; exact gf_u32 g h (by omega) hq

theorem hM₂_of (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (st1 : DState) :
    NM C₂ (M41 C₂ (nd C₁).length st1) := by
  rw [← Agree2.nd g₁ h]; exact g₂.nm41 st1

/-! ## The blocks of label 47 -/

theorem pair_pre47 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState}
    (hpass : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {i : Nat} (hi : i < (fRecs C₁).length) (hv : fieldVariable (fR C₁ i hi) = true) (a₁ t₁ a₂ t₂ : Addr) :
    RunPair C₁ C₂ 0x1908 (neOut (V41 C₁ i) a₁ t₁) (neOut (V41 C₂ i) a₂ t₂) (M41 C₁ (nd C₁).length st1)
      (M41 C₂ (nd C₁).length st1) 0x1932
      (W47 C₁ i a₁ t₁ (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (W47 C₂ i a₂ t₂ (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hi₂ := gf_k₂ g₁ h h40 hi
  have hq := (g₁.offFit h40 hpass hi hv).1
  have hu := gf_u32R g₁ h h40 hi hi₂ (by have := (g₁.offFit h40 hpass hi hv); omega)
  have hpass₂ : decFixedPass (D C₂.m C₂.a) (childOf C₂) (sl C₂).p (endAddr C₂.m C₂.a) (fRecs C₂) (stA C₂) =
      .ok st1 := by rw [passSame_full g₁ h h40]; exact hpass
  have r₁ := pre47_acc g₁ h40 hpass hi hv a₁ t₁
  have r₂ := pre47_acc g₂ h40₂ hpass₂ hi₂ (gf_var₂ g₁ h h40 hi hv) a₂ t₂
  rw [Agree2.nd g₁ h, hu] at r₂
  have hf : fR C₂ i hi₂ = fR C₁ i hi := fR_same g₁ h h40 hi₂ hi
  have hA : pre47_acc_A (C := C₂) (i := i) hi₂ = pre47_acc_A (C := C₁) (i := i) hi := by
    unfold pre47_acc_A
    simp only [h.base, h.sp, Agree2.sp1 h, Agree2.cur h, Agree2.ctx h, Agree2.node h, fAddr_same g₁ h,
      Agree2.pos g₁ h, hf]
  endF

theorem pair_s47Nok (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState} {i : Nat}
    (hi : i < (fRecs C₁).length) (hq : pos C₁.m C₁.a + (fR C₁ i hi).sszOffset + 4 ≤ endAddr C₁.m C₁.a)
    (hstart64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) < 2 ^ 64)
    (hok : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) ≤ scope C₁.m C₁.a) :
    RunPair C₁ C₂ 0x1932 (W47 C₁ i 0 (ofN (scope C₁.m C₁.a)) (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (W47 C₂ i 0 (ofN (scope C₂.m C₂.a)) (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1) 0x1944 (V49 C₁) (V49 C₂)
      (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1) := by
  have hi₂ := gf_k₂ g₁ h h40 hi
  have hu := gf_u32R g₁ h h40 hi hi₂ hq
  have r₁ := s47Nok_acc g₁ (st1 := st1) hi hstart64 hok
  have r₂ := s47Nok_acc g₂ (st1 := st1) hi₂ (by rw [hu]; exact hstart64)
    (by rw [hu, Agree2.scope g₁ h]; exact hok)
  rw [Agree2.nd g₁ h, hu] at r₂
  have hA : s47Nok_acc_A (C := C₂) = s47Nok_acc_A (C := C₁) := by unfold s47Nok_acc_A; simp only [h.base]
  endF

theorem pair_s47Nbad (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState} {i : Nat}
    (hi : i < (fRecs C₁).length) (hq : pos C₁.m C₁.a + (fR C₁ i hi).sszOffset + 4 ≤ endAddr C₁.m C₁.a)
    (hstart64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) < 2 ^ 64)
    (hok : ¬u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) ≤ scope C₁.m C₁.a) :
    RunPair C₁ C₂ 0x1932 (W47 C₁ i 0 (ofN (scope C₁.m C₁.a)) (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (W47 C₂ i 0 (ofN (scope C₂.m C₂.a)) (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1) 0x1cbe (viewErr C₁ Status.OFFSET_PAST_SCOPE)
      (viewErr C₂ Status.OFFSET_PAST_SCOPE) (Frm C₁) (Frm C₂) := by
  have hi₂ := gf_k₂ g₁ h h40 hi
  have hu := gf_u32R g₁ h h40 hi hi₂ hq
  have r₁ := s47Nbad_acc g₁ (st1 := st1) hi hstart64 hok
  have r₂ := s47Nbad_acc g₂ (st1 := st1) hi₂ (by rw [hu]; exact hstart64)
    (by rw [hu, Agree2.scope g₁ h]; exact hok)
  rw [Agree2.nd g₁ h, hu] at r₂
  have hA : s47Nbad_acc_A (C := C₂) = s47Nbad_acc_A (C := C₁) := by unfold s47Nbad_acc_A; simp only [h.base]
  endF

theorem pair_s47Jok (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState} {i j : Nat}
    (hi : i < (fRecs C₁).length) (hj : j < (fRecs C₁).length)
    (hqi : pos C₁.m C₁.a + (fR C₁ i hi).sszOffset + 4 ≤ endAddr C₁.m C₁.a)
    (hqj : pos C₁.m C₁.a + (fR C₁ j hj).sszOffset + 4 ≤ endAddr C₁.m C₁.a)
    (hstart64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) < 2 ^ 64)
    (hstop64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset) < 2 ^ 64)
    (hok : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) ≤ u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)) :
    RunPair C₁ C₂ 0x1932
      (W47 C₁ i (ofN (fAddr C₁ j)) (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)))
        (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (W47 C₂ i (ofN (fAddr C₂ j)) (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)))
        (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1) 0x18bc (V41 C₁ j) (V41 C₂ j)
      (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hi₂ := gf_k₂ g₁ h h40 hi
  have hj₂ := gf_k₂ g₁ h h40 hj
  have hui := gf_u32R g₁ h h40 hi hi₂ hqi
  have huj := gf_u32R g₁ h h40 hj hj₂ hqj
  have r₁ := s47Jok_acc g₁ h40 (st1 := st1) hi hj hstart64 hstop64 hok
  have r₂ := s47Jok_acc g₂ h40₂ (st1 := st1) hi₂ hj₂ (by rw [hui]; exact hstart64) (by rw [huj]; exact hstop64)
    (by rw [hui, huj]; exact hok)
  rw [Agree2.nd g₁ h, hui, huj] at r₂
  have hA : s47Jok_acc_A (C := C₂) = s47Jok_acc_A (C := C₁) := by unfold s47Jok_acc_A; simp only [h.base]
  endF

theorem pair_s47Jbad (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {st1 : DState} {i j : Nat}
    (hi : i < (fRecs C₁).length) (hj : j < (fRecs C₁).length)
    (hqi : pos C₁.m C₁.a + (fR C₁ i hi).sszOffset + 4 ≤ endAddr C₁.m C₁.a)
    (hqj : pos C₁.m C₁.a + (fR C₁ j hj).sszOffset + 4 ≤ endAddr C₁.m C₁.a)
    (hstart64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) < 2 ^ 64)
    (hstop64 : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset) < 2 ^ 64)
    (hok : ¬u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) ≤ u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)) :
    RunPair C₁ C₂ 0x1932
      (W47 C₁ i (ofN (fAddr C₁ j)) (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)))
        (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (W47 C₂ i (ofN (fAddr C₂ j)) (ofN (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ j hj).sszOffset)))
        (u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)))
      (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₁).length st1) 0x1cbe (viewErr C₁ Status.OFFSET_UNORDERED)
      (viewErr C₂ Status.OFFSET_UNORDERED) (Frm C₁) (Frm C₂) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hi₂ := gf_k₂ g₁ h h40 hi
  have hj₂ := gf_k₂ g₁ h h40 hj
  have hui := gf_u32R g₁ h h40 hi hi₂ hqi
  have huj := gf_u32R g₁ h h40 hj hj₂ hqj
  have r₁ := s47Jbad_acc g₁ h40 (st1 := st1) hi hj hstart64 hstop64 hok
  have r₂ := s47Jbad_acc g₂ h40₂ (st1 := st1) hi₂ hj₂ (by rw [hui]; exact hstart64) (by rw [huj]; exact hstop64)
    (by rw [hui, huj]; exact hok)
  rw [Agree2.nd g₁ h, hui, huj] at r₂
  have hA : s47Jbad_acc_A (C := C₂) = s47Jbad_acc_A (C := C₁) := by unfold s47Jbad_acc_A; simp only [h.base]
  endF

end

end Ssz.RISCV64.ssz_decode_value.Pub
