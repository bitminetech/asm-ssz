import SszProofs.RISCV64.ssz_decode_value.PubGEb1

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value.PathE
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

section
variable {C₁ C₂ : Call}

theorem sl52_same (g : Good C₁) (h : Agree2 C₁ C₂) (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList)
    (k : Nat) : sl52 C₂ k = sl52 C₁ k := by
  unfold sl52
  rw [Agree2.stA g h, Agree2.bA g h, Agree2.en g h hs]

theorem start52_same (g : Good C₁) (h : Agree2 C₁ C₂) (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) :
    st52 C₂ = st52 C₁ := by
  unfold st52
  rw [Agree2.rA g h, Agree2.bA g h, Agree2.stA g h, Agree2.cnt g h hs, Agree2.en g h hs]

theorem kid52 (g : Good C₁) (h30 : Is30 C₁) (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList)
    (hes : (en C₁).sszSize ≠ 0) (h0 : scope C₁.m C₁.a ≠ 0)
    (hm : scope C₁.m C₁.a % (en C₁).sszSize = 0) (hl : cnt C₁ ≤ (nd C₁).length)
    {k : Nat} (hk : k < cnt C₁) {st : DState} (hp : (List.range k).foldlM (f52 C₁) (st52 C₁) = .ok st) :
    TopCall C₁.m C₁.a (nd C₁).element (sl52 C₁ k) (en C₁).sszSize st := by
  obtain ⟨hk1, hk2, hk3⟩ := kindsE g hs
  exact DecCall.elemFixed (rA C₁) (bA C₁) (stA C₁) (PathE.Good.partAtE g h30) hk1 hk2 hk3 hes h0 hm hl k hk st hp

theorem pair_pre52 (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) {k : Nat} (hk : k < cnt C₁) (st : DState) :
    RunPair C₁ C₂ 0x169a (W52 C₁ k) (W52 C₂ k) (M52 C₁ st) (M52 C₂ st) 0x16b4 (Rc52 C₁ k) (Rc52 C₂ k)
      (CallM C₁ (sl52 C₁ k) (en C₁).sszSize st (fun _ => True))
      (CallM C₂ (sl52 C₁ k) (en C₁).sszSize st (fun _ => True)) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have h30₂ := (Agree2.is30 g₁ h).mpr h30
  have hs₂ : (nd C₂).kind = kindVector ∨ (nd C₂).kind = kindList := by rw [Agree2.nd g₁ h]; exact hs
  have hk₂ : k < cnt C₂ := by rw [Agree2.cnt g₁ h hs]; exact hk
  have r₁ := pre52_acc g₁ h30 hs hk (st := st)
  have r₂ := pre52_acc g₂ h30₂ hs₂ hk₂ (st := st)
  have hA : pre52_acc_A (C := C₂) = pre52_acc_A (C := C₁) := by
    unfold pre52_acc_A
    simp only [h.base, Agree2.sp1 h, Agree2.eAddr g₁ h, Agree2.nd g₁ h, Agree2.nodeAddr g₁ h]
  rw [hA] at r₂
  have r := RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2
  exact r.mono (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
    (fun mem hm => by rw [sl52_same g₁ h hs, Agree2.en g₁ h hs] at hm; exact hm)

theorem pair_call52 (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) {k : Nat} (hk : k < cnt C₁) {st : DState}
    (hcall₁ : TopCall C₁.m C₁.a (nd C₁).element (sl52 C₁ k) (en C₁).sszSize st)
    (hcall₂ : TopCall C₂.m C₂.a (nd C₁).element (sl52 C₁ k) (en C₁).sszSize st)
    (hw₁ : WalkStoresIn C₁.m C₁.a st) (hw₂ : WalkStoresIn C₂.m C₂.a st) :
    let v := f52 C₁ st k
    RunPair C₁ C₂ 0x169a (W52 C₁ k) (W52 C₂ k) (M52 C₁ st) (M52 C₂ st)
      0x16b8 (A52 C₁ k (codeOf v)) (A52 C₂ k (codeOf v))
      (AfterM C₁ v (fun _ => True)) (AfterM C₂ v (fun _ => True)) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  obtain ⟨ht, hpos, hfp⟩ := callFit C₁.m C₁.a _ _ _ _ g₁.ent hcall₁
  have r11₂ : Rc52 C₂ k 11 = some (ofN ((D C₂.m C₂.a).nodeAddr (nd C₁).element)) := by
    unfold Rc52 PathE.eAddr
    rw [Agree2.nd g₁ h]
    rfl
  have cl := selfCallAnyPair holdsOfResult gp at_534 (by have := span_ge; omega) (by decide) (by decide)
    hcall₁ hcall₂
    (fun hw m' sl hs => Ssz.Proofs.Reference.DecodeRequests2.write_call_fresh g₁.ent hw hcall₁ hw₁ hs)
    (fun hw m' sl hs => Ssz.Proofs.Reference.DecodeRequests2.write_call_fresh g₂.ent hw hcall₂ hw₂ hs)
    ht hpos hfp (P₁ := fun _ => True) (P₂ := fun _ => True) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (R₁ := Rc52 C₁ k) (R₂ := Rc52 C₂ k) rfl rfl rfl rfl rfl rfl rfl r11₂ rfl rfl
  rw [childOfAgree g₁ h hcall₁] at cl
  exact (pair_pre52 gp h30 hs hk st).trans (cl.mono (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
    (by unfold A52 keep; wkrF) (by unfold A52 keep; wkrF) (fun _ h => h) (fun _ h => h))

theorem pair_err52 (gp : GoodPair C₁ C₂) {k x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) :
    RunPair C₁ C₂ 0x16b8 (A52 C₁ k x) (A52 C₂ k x) (AfterM C₁ (.error x) (fun _ => True))
      (AfterM C₂ (.error x) (fun _ => True)) 0x18fe (viewErr C₁ x) (viewErr C₂ x) (Frm C₁) (Frm C₂) := by
  have r₁ := err52_acc gp.g₁ (k := k) hx0 hx64
  have r₂ := err52_acc gp.g₂ (k := k) hx0 hx64
  have eqA : err52_acc_A (C := C₂) = err52_acc_A (C := C₁) := by unfold err52_acc_A; rw [gp.agree.base]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_ok52 (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) {k : Nat} (hk : k < cnt C₁) (st : DState) :
    RunPair C₁ C₂ 0x16b8 (A52 C₁ k 0) (A52 C₂ k 0) (AfterM C₁ (.ok st) (fun _ => True))
      (AfterM C₂ (.ok st) (fun _ => True)) 0x169a (W52 C₁ (k + 1)) (W52 C₂ (k + 1))
      (AfterM C₁ (.ok st) (fun _ => True)) (AfterM C₂ (.ok st) (fun _ => True)) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have h30₂ := (Agree2.is30 g₁ h).mpr h30
  have hs₂ : (nd C₂).kind = kindVector ∨ (nd C₂).kind = kindList := by rw [Agree2.nd g₁ h]; exact hs
  have hk₂ : k < cnt C₂ := by rw [Agree2.cnt g₁ h hs]; exact hk
  have r₁ := ok52_acc g₁ h30 hs hk (st2 := st)
  have r₂ := ok52_acc g₂ h30₂ hs₂ hk₂ (st2 := st)
  have eqA : ok52_acc_A (C := C₂) = ok52_acc_A (C := C₁) := by
    unfold ok52_acc_A
    simp only [h.base, Agree2.eAddr g₁ h, Agree2.nd g₁ h, Agree2.nodeAddr g₁ h]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

end

end Ssz.RISCV64.ssz_decode_value.Pub
