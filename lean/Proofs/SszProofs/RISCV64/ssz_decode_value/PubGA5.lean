import SszProofs.RISCV64.ssz_decode_value.PubGA4

/-! Group A for two calls, part 5: the copy of the leaf (`COPY_IN` and the `cursor.pos` store) for
two calls: the byte loop by induction with the pair invariant. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

set_option hygiene false in
local macro "endP" : tactic =>
  `(tactic| (rw [hA] at r₂; exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2))

/-- The view of the byte loop keeps the registers it does not set. -/
theorem cpV_keep {R : Regs} (h29 : R 29 = none) (h30 : R 30 = none) (h31 : R 31 = none) (c src n j : Nat) :
    ∀ x v, R x = some v → cpV R c src n j x = some v := by
  intro x v hx
  unfold cpV
  by_cases e31 : x = 31
  · subst e31; rw [h31] at hx; cases hx
  rw [Function.update_of_ne e31]
  by_cases e30 : x = 30
  · subst e30; rw [h30] at hx; cases hx
  rw [Function.update_of_ne e30]
  by_cases e29 : x = 29
  · subst e29; rw [h29] at hx; cases hx
  rw [Function.update_of_ne e29]
  exact hx

section
variable {C₁ C₂ : Call}

theorem pair_copySd (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) :
    RunPair C₁ C₂ 0x1238 (VC C₁) (VC C₂) (M0 C₁) (M0 C₂) 0x123c (VC C₁) (VC C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ { st0 C₁ with pos := (st0 C₁).pos + (nd C₁).sszSize } mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ { st0 C₂ with pos := (st0 C₂).pos + (nd C₂).sszSize } mem) := by
  have r₁ := copySd_acc g₁
  have r₂ := copySd_acc g₂
  have hA : copySd_acc_A (C := C₂) = copySd_acc_A (C := C₁) := by
    unfold copySd_acc_A; simp only [h.base, Agree2.cur h]
  endP

theorem pair_copyJump (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} :
    RunPair C₁ C₂ 0x125e R₁ R₂ M₁ M₂ 0x18a2 R₁ R₂ M₁ M₂ := by
  have r₁ := copyJump_acc g₁ (R := R₁) (M := M₁)
  have r₂ := copyJump_acc g₂ (R := R₂) (M := M₂)
  have hA : copyJump_acc_A (C := C₂) = copyJump_acc_A (C := C₁) := by
    unfold copyJump_acc_A; simp only [h.base]
  endP

/-- The byte loop for two calls. -/
theorem copyLoopPair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) {R₁ R₂ : Regs}
    (h0₁ : R₁ 0 = none) (h16₁ : R₁ 16 = none) (h0₂ : R₂ 0 = none) (h16₂ : R₂ 16 = none)
    (hw₁ : writes C₁.m C₁.a = true) (hw₂ : writes C₂.m C₂.a = true) {st₁ st₂ : DState} {c src n : Nat}
    (hn : n < 2 ^ 64) (hfit : c + n ≤ 2 ^ 64)
    (hdst₁ : ∀ j < n, VR C₁ (ofN (c + j))) (hdst₂ : ∀ j < n, VR C₂ (ofN (c + j)))
    (hsrc₁ : ∀ j < n, pos C₁.m C₁.a ≤ src + j ∧ src + j < endAddr C₁.m C₁.a)
    (hsrc₂ : ∀ j < n, pos C₂.m C₂.a ≤ src + j ∧ src + j < endAddr C₂.m C₂.a) :
    ∀ k j, n - j = k → j ≤ n →
      RunPair C₁ C₂ (0x123c + 14) (cpV R₁ c src n j) (cpV R₂ c src n j) (cpM C₁ st₁ c src j) (cpM C₂ st₂ c src j)
        (0x123c + 0x22) (cpV R₁ c src n n) (cpV R₂ c src n n) (cpM C₁ st₁ c src n) (cpM C₂ st₂ c src n) := by
  intro k
  induction k with
  | zero =>
    intro j hd hj
    have hj' : j = n := by omega
    rw [hj']
    have r₁ := copyExit_acc g₁ copyL h0₁ (st := st₁) (c := c) (src := src) (n := n)
    have r₂ := copyExit_acc g₂ copyL h0₂ (st := st₂) (c := c) (src := src) (n := n)
    have hA : copyExit_acc_A (C := C₂) (N := 0x123c) = copyExit_acc_A (C := C₁) (N := 0x123c) := by
      unfold copyExit_acc_A; simp only [h.base]
    endP
  | succ k ih =>
    intro j hd hj
    have hjn : j < n := by omega
    have r₁ := copyIter_acc g₁ copyL h0₁ h16₁ hw₁ (st := st₁) (c := c) (src := src) (n := n) (j := j) hn hfit hjn
      (hdst₁ j hjn) (hsrc₁ j hjn)
    have r₂ := copyIter_acc g₂ copyL h0₂ h16₂ hw₂ (st := st₂) (c := c) (src := src) (n := n) (j := j) hn hfit hjn
      (hdst₂ j hjn) (hsrc₂ j hjn)
    have hA : copyIter_acc_A (C := C₂) (N := 0x123c) (c := c) (src := src) (j := j) =
        copyIter_acc_A (C := C₁) (N := 0x123c) (c := c) (src := src) (j := j) := by
      unfold copyIter_acc_A; simp only [h.base]
    rw [hA] at r₂
    exact (RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2).trans (ih (j + 1) (by omega) (by omega))

/-- The copy of the leaf, 0x1238 to label 288, for two calls. -/
theorem pair_copy0 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hs : (nd C₁).sszSize ≠ 0)
    (hin : inner C₁ = .ok (stL C₁)) (hE : (st0 C₁).pos + (nd C₁).sszSize ≤ endAddr C₁.m C₁.a) :
    RunPair C₁ C₂ 0x1238 (VC C₁) (VC C₂) (M0 C₁) (M0 C₂) 0x18a2 (viewOk C₁) (viewOk C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (stL C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (stL C₂) mem) := by
  have hs₂ : (nd C₂).sszSize ≠ 0 := by rw [Agree2.nd g₁ h]; exact hs
  have hE₂ : (st0 C₂).pos + (nd C₂).sszSize ≤ endAddr C₂.m C₂.a := by
    rw [Agree2.endAddr g₁ h, Agree2.st0 g₁ h hp, Agree2.nd g₁ h]; exact hE
  have hst : stL C₂ = stL C₁ := agr_stL g₁ h hp hE
  have hin₂ : inner C₂ = .ok (stL C₂) := by rw [← Agree2.inner g₁ h, hin, hst]
  have hpn : (nd C₂).sszSize = (nd C₁).sszSize := by rw [Agree2.nd g₁ h]
  have hpp : (sl C₂).p = (sl C₁).p := by rw [Agree2.sl g₁ h]
  have hps : (st0 C₂).pos = (st0 C₁).pos := by rw [Agree2.st0 g₁ h hp]
  have mid : RunPair C₁ C₂ 0x123c (VC C₁) (VC C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ { st0 C₁ with pos := (st0 C₁).pos + (nd C₁).sszSize } mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ { st0 C₂ with pos := (st0 C₂).pos + (nd C₂).sszSize } mem)
      (0x123c + 0x22) (VC C₁) (VC C₂)
      (cpM C₁ { st0 C₁ with pos := (st0 C₁).pos + (nd C₁).sszSize } (sl C₁).p (st0 C₁).pos (nd C₁).sszSize)
      (cpM C₂ { st0 C₂ with pos := (st0 C₂).pos + (nd C₂).sszSize } (sl C₁).p (st0 C₁).pos (nd C₁).sszSize) := by
    rcases g₁.ctxW01 with w0 | w1
    · have w0₂ : ctxWrite C₂.m C₂.a.ctx = 0 := by rw [Agree2.ctxWrite g₁ h]; exact w0
      have r₁ := copyInM_acc g₁ copyL (R := VC C₁) rfl rfl rfl
        (st := { st0 C₁ with pos := (st0 C₁).pos + (nd C₁).sszSize }) (c := (sl C₁).p) (src := (st0 C₁).pos)
        (n := (nd C₁).sszSize) w0
      have r₂ := copyInM_acc g₂ copyL (R := VC C₂) rfl rfl rfl
        (st := { st0 C₂ with pos := (st0 C₂).pos + (nd C₂).sszSize }) (c := (sl C₁).p) (src := (st0 C₁).pos)
        (n := (nd C₁).sszSize) w0₂
      have hA : copyInM_acc_A (C := C₂) (N := 0x123c) = copyInM_acc_A (C := C₁) (N := 0x123c) := by
        unfold copyInM_acc_A; simp only [h.base, agr_ctx h]
      rw [hA] at r₂
      exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2
    · have w1₂ : ctxWrite C₂.m C₂.a.ctx = 1 := by rw [Agree2.ctxWrite g₁ h]; exact w1
      have hw₁ : writes C₁.m C₁.a = true := g₁.writes_iff.mpr w1
      have hw₂ : writes C₂.m C₂.a = true := g₂.writes_iff.mpr w1₂
      obtain ⟨hfit, hdst₁, hsrc₁⟩ := copyHW g₁ hs hin hE hw₁
      obtain ⟨hfit₂, hdst₂, hsrc₂⟩ := copyHW g₂ hs₂ hin₂ hE₂ hw₂
      rw [hpn, hpp] at hdst₂
      rw [hpn, hps] at hsrc₂
      have hn : (nd C₁).sszSize < 2 ^ 64 := g₁.bounds.1
      have p₁ := copyPre_acc g₁ copyL (R := VC C₁) rfl rfl rfl rfl rfl (by decide) (by decide)
        (c := (sl C₁).p) (src := (st0 C₁).pos) (n := (nd C₁).sszSize) rfl rfl rfl rfl
        (st := { st0 C₁ with pos := (st0 C₁).pos + (nd C₁).sszSize }) w1 (by decide) (by decide)
      have e7 : VC C₂ 7 = some (ofN (st0 C₁).pos) := by rw [← hps]; rfl
      have e20 : VC C₂ 20 = some (ofN (sl C₁).p) := by rw [← hpp]; rfl
      have e6 : VC C₂ 6 = some (ofN (nd C₁).sszSize) := by rw [← hpn]; rfl
      have p₂ := copyPre_acc g₂ copyL (R := VC C₂) rfl rfl rfl rfl rfl (by decide) (by decide)
        (c := (sl C₁).p) (src := (st0 C₁).pos) (n := (nd C₁).sszSize) rfl e7 e20 e6
        (st := { st0 C₂ with pos := (st0 C₂).pos + (nd C₂).sszSize }) w1₂ (by decide) (by decide)
      have hA : copyPre_acc_A (C := C₂) (N := 0x123c) = copyPre_acc_A (C := C₁) (N := 0x123c) := by
        unfold copyPre_acc_A; simp only [h.base, agr_ctx h]
      rw [hA] at p₂
      have pre := RunPair.ofRun (C₁ := C₁) (C₂ := C₂) p₁.2.1 p₂.2.1 p₁.2.2.2 p₂.2.2.2
      have lp := copyLoopPair g₁ g₂ h (R₁ := VC C₁) (R₂ := VC C₂) rfl rfl rfl rfl hw₁ hw₂
        (st₁ := { st0 C₁ with pos := (st0 C₁).pos + (nd C₁).sszSize })
        (st₂ := { st0 C₂ with pos := (st0 C₂).pos + (nd C₂).sszSize })
        (c := (sl C₁).p) (src := (st0 C₁).pos) (n := (nd C₁).sszSize) hn hfit hdst₁ hdst₂ hsrc₁ hsrc₂
        (nd C₁).sszSize 0 (by omega) (by omega)
      exact (pre.trans lp).mono (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
        (cpV_keep rfl rfl rfl _ _ _ _) (cpV_keep rfl rfl rfl _ _ _ _) (fun _ h => h) (fun _ h => h)
  have conv : ∀ mem, cpM C₂ { st0 C₂ with pos := (st0 C₂).pos + (nd C₂).sszSize } (sl C₁).p (st0 C₁).pos
      (nd C₁).sszSize mem → Frm C₂ mem ∧ Cur C₂ (stL C₂) mem := by
    intro mem hm
    have e : stL C₂ = ({ st0 C₂ with pos := (st0 C₂).pos + (nd C₂).sszSize } : DState).store
        ((sl C₁).p, bytesAt C₂.m (st0 C₁).pos (nd C₁).sszSize) := by
      unfold stL; rw [hpp, hps, hpn]
    rw [e]; exact hm
  have R := ((pair_copySd g₁ g₂ h).trans (mid.trans (pair_copyJump g₁ g₂ h)))
  exact R.mono (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
    (by unfold viewOk keep VC; wkr) (by unfold viewOk keep VC; wkr) (fun _ h => h) conv

end

end Ssz.RISCV64.ssz_decode_value.Pub
