import SszProofs.RISCV64.ssz_decode_value.PubGF12

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {C₁ C₂ : Call}

theorem pair_e49 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)
    {st1 : DState} {i : Nat} (hf₁ : fv C₁ (nd C₁).length = fAddr C₁ i)
    (hf₂ : fv C₂ (nd C₂).length = fAddr C₂ i) :
    RunPair C₁ C₂ 0x1584 (V49 C₁) (V49 C₂) (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₂).length st1)
      0x1586 (V41 C₁ i) (V41 C₂ i) (M41 C₁ (nd C₁).length st1) (M41 C₂ (nd C₂).length st1) := by
  have r₁ := e49_acc g₁ (st1 := st1) hf₁
  have r₂ := e49_acc g₂ (st1 := st1) hf₂
  have eqA : e49_acc_A (C := C₂) = e49_acc_A (C := C₁) := by
    unfold e49_acc_A
    rw [h.base, Agree2.sp1 h]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_fErr49 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)
    {a₁ a₂ : Addr} {j c : Nat} {P₁ P₂ : Memory → Prop} (hc0 : c ≠ 0) (hc64 : c < 2 ^ 64) :
    RunPair C₁ C₂ 0x1630 (callView (WJ C₁ a₁ j) (codeOf (.error c))) (callView (WJ C₂ a₂ j) (codeOf (.error c)))
      (AfterMW C₁ (.error c) P₁) (AfterMW C₂ (.error c) P₂) 0x18fe (viewErr C₁ c) (viewErr C₂ c) (Frm C₁) (Frm C₂) := by
  have r₁ := fErr49_acc g₁ (s10 := a₁) (j := j) (P := P₁) hc0 hc64
  have r₂ := fErr49_acc g₂ (s10 := a₂) (j := j) (P := P₂) hc0 hc64
  have eqA : fErr49_acc_A (C := C₂) = fErr49_acc_A (C := C₁) := by
    unfold fErr49_acc_A
    rw [h.base]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_f49Nok (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)
    {a₁ a₂ : Addr} {j : Nat} {st : DState} :
    RunPair C₁ C₂ 0x1630 (callView (WJ C₁ a₁ j) (codeOf (.ok st))) (callView (WJ C₂ a₂ j) (codeOf (.ok st)))
      (AfterMW C₁ (.ok st) (LocW C₁ ((64, 0) :: loc41 C₁ (nd C₁).length)))
      (AfterMW C₂ (.ok st) (LocW C₂ ((64, 0) :: loc41 C₂ (nd C₂).length)))
      0x18a2 (viewOk C₁) (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ st mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ st mem) := by
  have r₁ := f49Nok_acc g₁ (s10 := a₁) (j := j) (st2 := st)
  have r₂ := f49Nok_acc g₂ (s10 := a₂) (j := j) (st2 := st)
  have eqA : f49Nok_acc_A (C := C₂) = f49Nok_acc_A (C := C₁) := by
    unfold f49Nok_acc_A
    rw [h.base, Agree2.sp1 h]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_f49Jok (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁)
    {a₁ a₂ : Addr} {i j : Nat} {st : DState} (hj : j < (fRecs C₁).length)
    (hS₁ : WalkStoresIn C₁.m C₁.a st) (hS₂ : WalkStoresIn C₂.m C₂.a st) (hfa : fAddr C₁ j < 2 ^ 64) :
    RunPair C₁ C₂ 0x1630 (callView (WJ C₁ a₁ i) (codeOf (.ok st))) (callView (WJ C₂ a₂ i) (codeOf (.ok st)))
      (AfterMW C₁ (.ok st) (LocW C₁ ((64, ofN (fAddr C₁ j)) :: loc41 C₁ (nd C₁).length)))
      (AfterMW C₂ (.ok st) (LocW C₂ ((64, ofN (fAddr C₂ j)) :: loc41 C₂ (nd C₂).length)))
      0x1586 (V41 C₁ j) (V41 C₂ j) (M41 C₁ (nd C₁).length st) (M41 C₂ (nd C₂).length st) := by
  have r₁ := f49Jok_acc g₁ (s10 := a₁) (i := i) hj hS₁ hfa (fAddr_ge g₁.ent j)
  have hfa₂ : fAddr C₂ j < 2 ^ 64 := by rw [fAddr_same g₁ h]; exact hfa
  have r₂ := f49Jok_acc g₂ (s10 := a₂) (i := i) (gf_k₂ g₁ h h40 hj) hS₂ hfa₂ (fAddr_ge g₂.ent j)
  have eqA : f49Jok_acc_A (C := C₂) = f49Jok_acc_A (C := C₁) := by
    unfold f49Jok_acc_A
    rw [h.base, Agree2.sp1 h]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_pre49 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h40 : Is40 C₁)
    {st1 st : DState}
    (hp : decFixedPass (D C₁.m C₁.a) (childOf C₁) (sl C₁).p (endAddr C₁.m C₁.a) (fRecs C₁) (stA C₁) = .ok st1)
    {i : Nat} (hi : i < (fRecs C₁).length) (hv : fieldVariable (fR C₁ i hi) = true)
    {a₁ a₂ : Addr} {stop : Nat} (hstop : stop < 2 ^ 64)
    (hle : u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset) ≤ stop) :
    RunPair C₁ C₂ 0x15d2 (neOut (V41 C₁ i) a₁ (ofN stop)) (neOut (V41 C₂ i) a₂ (ofN stop))
      (M41 C₁ (nd C₁).length st) (M41 C₂ (nd C₁).length st) 0x162c
      (WJ C₁ (ofN (fAddr C₁ i)) (fR C₁ i hi).node) (WJ C₂ (ofN (fAddr C₂ i)) (fR C₁ i hi).node)
      (CallM C₁ ⟨(sl C₁).p + (fR C₁ i hi).memOffset, (sl C₁).p, formPlace⟩
        (stop - u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)) st
        (LocW C₁ ((64, a₁) :: loc41 C₁ (nd C₁).length)))
      (CallM C₂ ⟨(sl C₁).p + (fR C₁ i hi).memOffset, (sl C₁).p, formPlace⟩
        (stop - u32At C₁.m (pos C₁.m C₁.a + (fR C₁ i hi).sszOffset)) st
        (LocW C₂ ((64, a₂) :: loc41 C₂ (nd C₂).length))) := by
  have h40₂ := (Agree2.is40 g₁ h).mpr h40
  have hi₂ := gf_k₂ g₁ h h40 hi
  have hv₂ := gf_var₂ g₁ h h40 hi hv
  have hp₂ := (passSame_full g₁ h h40).trans hp
  have hf := fR_same g₁ h h40 hi₂ hi
  obtain ⟨hq, he⟩ := g₁.offFit h40 hp hi hv
  have hu := gf_u32R g₁ h h40 hi hi₂ (hq.trans he)
  have r₁ := pre49_acc g₁ h40 (st := st) hp hi hv (a := a₁) hstop hle
  have r₂ := pre49_acc g₂ h40₂ (st := st) hp₂ hi₂ hv₂ (a := a₂) hstop (by rw [hu]; exact hle)
  have eqA : pre49_acc_A (C := C₂) hi₂ = pre49_acc_A (C := C₁) hi := by
    unfold pre49_acc_A
    simp only [h.base, Agree2.sp1 h, Agree2.ctx h, Agree2.pos g₁ h, fAddr_same g₁ h, hf]
  rw [eqA] at r₂
  have e := RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2
  have hlen : (nd C₂).length = (nd C₁).length := by rw [Agree2.nd g₁ h]
  exact e.mono
    (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
    (fun mem h => by rw [hlen]; exact h)
    (fun _ _ h => h) (fun x w => by rw [hf]; exact id) (fun _ h => h)
    (fun mem hm => by rw [hu, Agree2.sl g₁ h, hf] at hm; exact hm)

end

end Ssz.RISCV64.ssz_decode_value.Pub
