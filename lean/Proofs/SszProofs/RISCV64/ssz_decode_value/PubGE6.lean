import SszProofs.RISCV64.ssz_decode_value.PubGE4

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value.PathE
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

section
variable {C₁ C₂ : Call}

theorem f65_same (gp : GoodPair C₁ C₂) {count k : Nat} (hk : k < count)
    (tf : pos C₁.m C₁.a + 4 * count ≤ endAddr C₁.m C₁.a) :
    F65 C₂.m (pos C₂.m C₂.a) (scope C₂.m C₂.a) count () k =
    F65 C₁.m (pos C₁.m C₁.a) (scope C₁.m C₁.a) count () k := by
  have g := gp.g₁
  have h := gp.agree
  unfold F65
  have start : u32At C₂.m (pos C₁.m C₁.a + 4 * k) = u32At C₁.m (pos C₁.m C₁.a + 4 * k) :=
    agr_u32 g h (by omega) (by omega)
  rw [Agree2.pos g h, Agree2.scope g h, start]
  by_cases hn : k + 1 < count
  · simp only [if_pos hn]
    rw [agr_u32 g h (by omega) (by omega)]
  · simp only [if_neg hn]

theorem pair_step65 (gp : GoodPair C₁ C₂) {count k : Nat} (cl : count < 2 ^ 62) (hk : k < count)
    (tf : pos C₁.m C₁.a + 4 * count ≤ endAddr C₁.m C₁.a) :
    let d := step65Exit C₁ count k
    RunPair C₁ C₂ 0x1b52 (VK C₁ count k) (VK C₂ count k) (ME C₁) (ME C₂) d.pc
      (d.regs C₁ count k) (d.regs C₂ count k) (d.mem C₁) (d.mem C₂) := by
  have g := gp.g₁
  have h := gp.agree
  have tf₂ : pos C₂.m C₂.a + 4 * count ≤ endAddr C₂.m C₂.a := by rw [Agree2.pos g h, Agree2.endAddr g h]; exact tf
  have r₁ := step65_acc g cl hk tf
  have r₂ := step65_acc gp.g₂ cl hk tf₂
  have ea : step65_acc_A (C := C₂) (count := count) (k := k) = step65_acc_A (C := C₁) (count := count) (k := k) := by
    unfold step65_acc_A
    simp only [h.base, Agree2.pos g h, Agree2.scope g h]
    have start : u32At C₂.m (pos C₁.m C₁.a + 4 * k) = u32At C₁.m (pos C₁.m C₁.a + 4 * k) :=
      agr_u32 g h (by omega) (by omega)
    rw [start]
    by_cases hl : count ≤ k + 1
    · simp only [if_pos hl]
    · simp only [if_neg hl]
      rw [agr_u32 g h (by omega) (by omega)]
  have ex : step65Exit C₂ count k = step65Exit C₁ count k := by
    unfold step65Exit
    rw [f65_same gp hk tf]
  rw [ea, ex] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_enter65 (gp : GoodPair C₁ C₂) (count : Nat) :
    RunPair C₁ C₂ 0x1b50 (VT C₁ count) (VT C₂ count) (ME C₁) (ME C₂)
      0x1b52 (VK C₁ count 0) (VK C₂ count 0) (ME C₁) (ME C₂) := by
  have r₁ := enter65_acc gp.g₁ count
  have r₂ := enter65_acc gp.g₂ count
  have ea : enter65_acc_A (C := C₂) = enter65_acc_A (C := C₁) := by unfold enter65_acc_A; rw [gp.agree.base]
  rw [ea] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_exit65 (gp : GoodPair C₁ C₂) (count : Nat) (cl : count < 2 ^ 62) :
    RunPair C₁ C₂ 0x1b52 (VK C₁ count count) (VK C₂ count count) (ME C₁) (ME C₂)
      0x1bbe (VT C₁ count) (VT C₂ count) (ME C₁) (ME C₂) := by
  have r₁ := exit65_acc gp.g₁ count cl
  have r₂ := exit65_acc gp.g₂ count cl
  have ea : exit65_acc_A (C := C₂) = exit65_acc_A (C := C₁) := by unfold exit65_acc_A; rw [gp.agree.base]
  rw [ea] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem chkLoopPair (gp : GoodPair C₁ C₂) (H67 : E67Pair C₁ C₂) {count : Nat} (hes : (en C₁).sszSize = 0)
    (vt : varTable C₁.m (nd C₁) (scope C₁.m C₁.a) (endAddr C₁.m C₁.a) (pos C₁.m C₁.a) = .ok count)
    (cl : count < 2 ^ 62) :
    ∀ j k, k + j = count → (List.range k).foldlM (F65 C₁.m (pos C₁.m C₁.a) (scope C₁.m C₁.a) count) () = .ok () →
      OutcomePair C₁ C₂ 0x1b52 (VK C₁ count k) (VK C₂ count k) (ME C₁) (ME C₂) (tabV C₁ count) (tabV C₂ count) := by
  have tf := tab_fit vt
  intro j
  induction j with
  | zero =>
    intro k hk hp
    have e : k = count := by omega
    subst k
    have hc : checkOffsets C₁.m (pos C₁.m C₁.a) (scope C₁.m C₁.a) count = .ok () := by rw [chk_eq]; exact hp
    exact OutcomePair.preB (pair_exit65 gp count cl) (H67 count hes vt cl hc)
  | succ j ih =>
    intro k hk hp
    have hk₁ : k < count := by omega
    have run := pair_step65 gp cl hk₁ tf
    dsimp only at run
    cases he : F65 C₁.m (pos C₁.m C₁.a) (scope C₁.m C₁.a) count () k with
    | error x =>
      have ex : step65Exit C₁ count k = .refuse x := by unfold step65Exit; rw [he]
      rw [ex] at run
      have hc : checkOffsets C₁.m (pos C₁.m C₁.a) (scope C₁.m C₁.a) count = .error x := by
        rw [chk_eq]
        exact fold_err _ hk₁ hp he
      exact OutcomePair.ofErrB (tabV_err hc) (tabV_err ((checkOffsets_same gp tf).trans hc)) run
    | ok unit =>
      cases unit
      have hn := fold_succ _ k hp he
      by_cases hl : count ≤ k + 1
      · have ex : step65Exit C₁ count k = .done := by unfold step65Exit; rw [he]; exact if_pos hl
        rw [ex] at run
        have hc : checkOffsets C₁.m (pos C₁.m C₁.a) (scope C₁.m C₁.a) count = .ok () := by
          rw [chk_eq, show List.range count = List.range (k + 1) by rw [show count = k + 1 by omega]]
          exact hn
        exact OutcomePair.preB run (H67 count hes vt cl hc)
      · have ex : step65Exit C₁ count k = .next := by unfold step65Exit; rw [he]; exact if_neg hl
        rw [ex] at run
        exact OutcomePair.preB run (ih (k + 1) (by omega) hn)

theorem eTabPair (gp : GoodPair C₁ C₂) (H67 : E67Pair C₁ C₂) : ETabPair C₁ C₂ := by
  intro count hes _ vt cl
  exact OutcomePair.preB (pair_enter65 gp count) (chkLoopPair gp H67 hes vt cl count 0 (by omega) rfl)

end

end Ssz.RISCV64.ssz_decode_value.Pub
