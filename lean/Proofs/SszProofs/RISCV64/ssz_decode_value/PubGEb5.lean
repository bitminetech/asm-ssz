import SszProofs.RISCV64.ssz_decode_value.PubGEb4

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

theorem exit68_u {C : Call} (g : Good C) (st : DState) {count : Nat} (hc : count < 2 ^ 62) :
    RunCU C 0x1824 (W68 C count count) (M68 C st) 0x18a2 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) 1 := by
  have sp := span_ge
  have B := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := W68 C count count) (M := M68 C st) (T := 0x18a2) at_6a4
    (by omega) (by decide) rfl rfl
    (by rw [tk_geu (by omega) (by omega)]; simp) (by decide))
  exact B.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewOk keep; wkrF) (fun _ h => ⟨h.1, h.2.1.1⟩)

extract_lists exit68_u as exit68_acc

end Ssz.RISCV64.ssz_decode_value.PathE

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value.PathE
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable nestedStop)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable {C₁ C₂ : Call}

theorem nst_same (gp : GoodPair C₁ C₂) (count : Nat) : nst C₂ count = nst C₁ count := by
  unfold nst
  rw [Agree2.rA gp.g₁ gp.agree, Agree2.bA gp.g₁ gp.agree, Agree2.stA gp.g₁ gp.agree]

theorem pair_exit68 (gp : GoodPair C₁ C₂) (st : DState) {count : Nat} (hc : count < 2 ^ 62) :
    RunPair C₁ C₂ 0x1824 (W68 C₁ count count) (W68 C₂ count count) (M68 C₁ st) (M68 C₂ st)
      0x18a2 (viewOk C₁) (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ st mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ st mem) := by
  have r₁ := exit68_acc gp.g₁ st hc
  have r₂ := exit68_acc gp.g₂ st hc
  have eqA : exit68_acc_A (C := C₂) = exit68_acc_A (C := C₁) := by unfold exit68_acc_A; rw [gp.agree.base]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem loop68Pair (gp : GoodPair C₁ C₂) (h30 : Is30 C₁) (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList)
    (hes : (en C₁).sszSize = 0) {count : Nat} (cl : count < 2 ^ 62)
    (vt₁ : varTable C₁.m (nd C₁) (scope C₁.m C₁.a) (endAddr C₁.m C₁.a) (pos C₁.m C₁.a) = .ok count)
    (vt₂ : varTable C₂.m (nd C₂) (scope C₂.m C₂.a) (endAddr C₂.m C₂.a) (pos C₂.m C₂.a) = .ok count)
    (hc₁ : checkOffsets C₁.m (pos C₁.m C₁.a) (scope C₁.m C₁.a) count = .ok ())
    (hc₂ : checkOffsets C₂.m (pos C₂.m C₂.a) (scope C₂.m C₂.a) count = .ok ()) :
    ∀ j k st, k + j = count → (List.range k).foldlM (g68 C₁ count) (nst C₁ count) = .ok st →
      (List.range k).foldlM (g68 C₂ count) (nst C₂ count) = .ok st → WalkStoresIn C₁.m C₁.a st → WalkStoresIn C₂.m C₂.a st →
      OutcomePair C₁ C₂ 0x1824 (W68 C₁ count k) (W68 C₂ count k) (M68 C₁ st) (M68 C₂ st) (tabV C₁ count) (tabV C₂ count) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have h30₂ := (Agree2.is30 g₁ h).mpr h30
  have hnd := Agree2.nd g₁ h
  have hen := Agree2.en g₁ h hs
  have hs₂ : (nd C₂).kind = kindVector ∨ (nd C₂).kind = kindList := by rw [hnd]; exact hs
  have hes₂ : (en C₂).sszSize = 0 := by rw [hen]; exact hes
  have tf := tab_fit vt₁
  have scl := PathE.Good.scopeLtE g₁ h30
  intro j
  induction j with
  | zero =>
    intro k st hk hp₁ hp₂ _ _
    have e : k = count := by omega
    subst k
    have v₁ : tabV C₁ count = .ok st := by rw [tabV_eq hc₁]; exact hp₁
    have v₂ : tabV C₂ count = .ok st := by rw [tabV_eq hc₂]; exact hp₂
    exact OutcomePair.ofOkB v₁ v₂ (pair_exit68 gp st cl)
  | succ j ih =>
    intro k st hk hp₁ hp₂ hw₁ hw₂
    have hkc : k < count := by omega
    obtain ⟨hstart, hstop⟩ := offsets68_same gp hkc tf
    have call₁ := call68T g₁ h30 hs hes vt₁ hc₁ hkc hp₁
    have call₂ : TopCall C₂.m C₂.a (nd C₁).element (sl68 st) (stop68 C₁ count k - start68 C₁ k) st := by
      have c := call68T g₂ h30₂ hs₂ hes₂ vt₂ hc₂ hkc hp₂
      rw [hnd, hstart, hstop] at c
      exact c
    have hle : start68 C₁ k ≤ stop68 C₁ count k := start_le_stop hc₁ hkc
    have hst : stop68 C₁ count k < 2 ^ 64 := by
      unfold stop68 nestedStop
      split
      · have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C₁.m (pos C₁.m C₁.a + 4 * (k + 1)); omega
      · omega
    have same : g68 C₂ count st k = g68 C₁ count st k := by
      rw [g68_child C₂, g68_child C₁, hnd, hstart, hstop]
      exact childOfAgree g₁ h call₁
    have S := pair_call68 gp cl hkc tf call₁ call₂ hle hst hw₁ hw₂
    dsimp only at S
    cases hres : g68 C₁ count st k with
    | error x =>
      rw [hres] at S
      obtain ⟨hx0, hx64⟩ := callErrPos C₁.m C₁.a _ _ _ st x g₁.ent call₁ (by rw [← childOf_eq, ← g68_child]; exact hres)
      have v₁ : tabV C₁ count = .error x := by rw [tabV_eq hc₁]; exact foldR_err hkc hp₁ hres
      have v₂ : tabV C₂ count = .error x := by rw [tabV_eq hc₂]; exact foldR_err hkc hp₂ (same.trans hres)
      exact OutcomePair.ofErrB v₁ v₂ (S.trans (pair_err68 gp hx0 hx64))
    | ok st' =>
      rw [hres] at S
      have ws₁ := g₁.walkCall call₁ hw₁ (by rw [← g68_child]; exact hres)
      have ws₂ := g₂.walkCall call₂ hw₂ (by rw [childOfAgree g₁ h call₁, ← g68_child]; exact hres)
      have H := ih (k + 1) st' (by omega) (foldR_succ hp₁ hres) (foldR_succ hp₂ (same.trans hres)) ws₁ ws₂
      exact OutcomePair.preB (S.trans (pair_ok68 gp st')) (H.weakB (fun _ _ h => h) (fun _ _ h => h)
        (fun _ h => ⟨h.1, ⟨h.2.1 st' rfl, sinOf g₁ ws₁⟩, h.2.2⟩)
        (fun _ h => ⟨h.1, ⟨h.2.1 st' rfl, sinOf g₂ ws₂⟩, h.2.2⟩))

end

end Ssz.RISCV64.ssz_decode_value.Pub
