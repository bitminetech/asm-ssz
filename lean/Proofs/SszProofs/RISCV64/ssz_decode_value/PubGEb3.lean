import SszProofs.RISCV64.ssz_decode_value.PubGEb2

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem exit52_u {C : Call} (g : Good C) (st : DState) :
    RunCU C 0x1a5a (W52 C (cnt C)) (M52 C st) 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) 1 := by
  have sp := span_ge
  have B := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (W52 C (cnt C)) 0 (some 0))
      (M := M52 C st) (T := 0x1c62) (vx := ofN (cnt C - cnt C)) (vy := ofN 0) at_51a (by omega) (by decide)
      rfl rfl (by rw [Nat.sub_self]; decide) (by decide)))
  exact (B.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewOk keep; wkrF) (fun _ h => ⟨h.1, h.2.1⟩))

extract_lists exit52_u as exit52_acc

end Ssz.RISCV64.ssz_decode_value.PathE

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value.PathE
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

section
variable {C₁ C₂ : Call}

theorem pair_exit52 (gp : GoodPair C₁ C₂)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) (st : DState) :
    RunPair C₁ C₂ 0x1a5a (W52 C₁ (cnt C₁)) (W52 C₂ (cnt C₁)) (M52 C₁ st) (M52 C₂ st)
      0x1c62 (viewOk C₁) (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ st mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ st mem) := by
  have r₁ := exit52_acc gp.g₁ st
  have r₂ := exit52_acc gp.g₂ st
  rw [Agree2.cnt gp.g₁ gp.agree hs] at r₂
  have eqA : exit52_acc_A (C := C₂) = exit52_acc_A (C := C₁) := by
    unfold exit52_acc_A
    rw [gp.agree.base]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem loop52Pair (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList)
    (hes : (en C₁).sszSize ≠ 0) (h0 : scope C₁.m C₁.a ≠ 0)
    (hm : scope C₁.m C₁.a % (en C₁).sszSize = 0) (hl : cnt C₁ ≤ (nd C₁).length) :
    ∀ j k st, k + j = cnt C₁ → (List.range k).foldlM (f52 C₁) (st52 C₁) = .ok st →
      (List.range k).foldlM (f52 C₂) (st52 C₂) = .ok st → WalkStoresIn C₁.m C₁.a st → WalkStoresIn C₂.m C₂.a st →
      OutcomePair C₁ C₂ 0x1a5a (W52 C₁ k) (W52 C₂ k) (M52 C₁ st) (M52 C₂ st) (fixV C₁) (fixV C₂) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have h30₂ := (Agree2.is30 g₁ h).mpr h30
  have hnd := Agree2.nd g₁ h
  have hen := Agree2.en g₁ h hs
  have hcnt := Agree2.cnt g₁ h hs
  have hscope := Agree2.scope g₁ h
  have hs₂ : (nd C₂).kind = kindVector ∨ (nd C₂).kind = kindList := by rw [hnd]; exact hs
  have hes₂ : (en C₂).sszSize ≠ 0 := by rw [hen]; exact hes
  have h0₂ : scope C₂.m C₂.a ≠ 0 := by rw [hscope]; exact h0
  have hm₂ : scope C₂.m C₂.a % (en C₂).sszSize = 0 := by rw [hscope, hen]; exact hm
  have hl₂ : cnt C₂ ≤ (nd C₂).length := by rw [hcnt, hnd]; exact hl
  intro j
  induction j with
  | zero =>
    intro k st hk hp₁ hp₂ _ _
    have e : k = cnt C₁ := by omega
    subst k
    have v₁ : fixV C₁ = .ok st := by rw [fixV_eq]; exact hp₁
    have v₂ : fixV C₂ = .ok st := by rw [fixV_eq, hcnt]; exact hp₂
    exact OutcomePair.ofOkB v₁ v₂ (pair_exit52 gp hs st)
  | succ j ih =>
    intro k st hk hp₁ hp₂ hw₁ hw₂
    have hk₁ : k < cnt C₁ := by omega
    have hk₂ : k < cnt C₂ := by omega
    have call₁ := kid52 g₁ h30 hs hes h0 hm hl hk₁ hp₁
    have call₂ : TopCall C₂.m C₂.a (nd C₁).element (sl52 C₁ k) (en C₁).sszSize st := by
      have cl := kid52 g₂ h30₂ hs₂ hes₂ h0₂ hm₂ hl₂ hk₂ hp₂
      rw [hnd, sl52_same g₁ h hs, hen] at cl
      exact cl
    have same : f52 C₂ st k = f52 C₁ st k := by
      unfold f52
      rw [hnd, sl52_same g₁ h hs, hen]
      exact childOfAgree g₁ h call₁
    have S := pair_call52 gp h30 hs hk₁ call₁ call₂ hw₁ hw₂
    dsimp only at S
    cases hres : f52 C₁ st k with
    | error x =>
      rw [hres] at S
      obtain ⟨hx0, hx64⟩ := callErrPos C₁.m C₁.a _ _ _ st x g₁.ent call₁ (by rw [← childOf_eq]; exact hres)
      have v₁ : fixV C₁ = .error x := by rw [fixV_eq]; exact foldR_err hk₁ hp₁ hres
      have v₂ : fixV C₂ = .error x := by rw [fixV_eq]; exact foldR_err hk₂ hp₂ (same.trans hres)
      exact OutcomePair.ofErrB v₁ v₂ (S.trans (pair_err52 gp hx0 hx64))
    | ok st' =>
      rw [hres] at S
      have ws₁ := g₁.walkCall call₁ hw₁ hres
      have ws₂ := g₂.walkCall call₂ hw₂ (by rw [childOfAgree g₁ h call₁]; exact hres)
      have H := ih (k + 1) st' (by omega) (foldR_succ hp₁ hres) (foldR_succ hp₂ (same.trans hres)) ws₁ ws₂
      exact OutcomePair.preB (S.trans (pair_ok52 gp h30 hs hk₁ st')) (H.weakB (fun _ _ h => h) (fun _ _ h => h)
        (fun _ h => ⟨h.1, h.2.1 st' rfl, sinOf g₁ ws₁⟩) (fun _ h => ⟨h.1, h.2.1 st' rfl, sinOf g₂ ws₂⟩))

theorem e52Pair (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) (hP₁ : PartW C₁) (hP₂ : PartW C₂) :
    E52Pair C₁ C₂ := by
  intro hes h0 hm hl
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have same := start52_same g₁ h hs
  have ws₁ := wsPR g₁ hP₁ _ _ (st52_writes C₁)
  have ws₂ := wsPR g₂ hP₂ _ _ (st52_writes C₂)
  rw [same] at ws₂
  have H := loop52Pair gp h30 hs hes h0 hm hl (cnt C₁) 0 (st52 C₁) (by omega) rfl
    (by rw [same]; rfl) ws₁ ws₂
  exact H.weakB
    (by unfold W52; simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]; unfold V52 keep; wkrF)
    (by unfold W52; simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]; unfold V52 keep; wkrF)
    (fun _ h => ⟨h.1, h.2, sinOf g₁ ws₁⟩)
    (fun mem h => by rw [same] at h; exact ⟨h.1, h.2, sinOf g₂ ws₂⟩)

end

end Ssz.RISCV64.ssz_decode_value.Pub
