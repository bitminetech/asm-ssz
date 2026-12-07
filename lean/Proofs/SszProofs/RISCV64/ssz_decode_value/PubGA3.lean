import SszProofs.RISCV64.ssz_decode_value.PubGA2
import SszProofs.RISCV64.ssz_decode_value.PubA4

/-! Group A for two calls, part 3: the dispatch pairs (`RunPair` of each dispatch path) and the
outcome tools. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value

set_option maxRecDepth 100000

section
variable {C₁ C₂ : Call}

theorem agr_node (h : Agree2 C₁ C₂) : C₂.a.node = C₁.a.node := by rw [h.a] <;> rfl
theorem agr_slot (h : Agree2 C₁ C₂) : C₂.a.slot = C₁.a.slot := by rw [h.a] <;> rfl
theorem agr_ctx (h : Agree2 C₁ C₂) : C₂.a.ctx = C₁.a.ctx := by rw [h.a] <;> rfl
theorem agr_cursor (h : Agree2 C₁ C₂) : C₂.a.cursor = C₁.a.cursor := by rw [h.a] <;> rfl

/-! ## Outcome tools -/

theorem OutcomePair.pre {N N1 : Nat} {R₁ R₂ R₁1 R₂1 : Regs} {M₁ M₂ M₁1 M₂1 : Memory → Prop}
    {v₁ v₂ : Except Nat DState}
    (h1 : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ N1 R₁1 R₂1 M₁1 M₂1) (h2 : OutcomePair C₁ C₂ N1 R₁1 R₂1 M₁1 M₂1 v₁ v₂) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨h2.1, fun st e => h1.trans (h2.2.1 st e), fun c e => h1.trans (h2.2.2 c e)⟩

theorem OutcomePair.err {N : Nat} {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} {v₁ v₂ : Except Nat DState} {c : Nat}
    (hv : v₁ = v₂) (h₁ : v₁ = .error c)
    (h : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x18fe (viewErr C₁ c) (viewErr C₂ c) (Frm C₁) (Frm C₂)) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨hv, fun st e => (by rw [h₁] at e; cases e), fun c' e => (by rw [h₁] at e; cases e; exact h)⟩

theorem OutcomePair.ok {N : Nat} {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} {v₁ v₂ : Except Nat DState} {st : DState}
    (hv : v₁ = v₂) (h₁ : v₁ = .ok st)
    (h : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x18a2 (viewOk C₁) (viewOk C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ st mem) (fun mem => Frm C₂ mem ∧ Cur C₂ st mem)) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨hv, fun st' e => (by rw [h₁] at e; cases e; exact h), fun c e => (by rw [h₁] at e; cases e)⟩

/-! ## The dispatch pairs -/

theorem pair_pre20 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace)
    (hs : (nd C₁).sszSize ≠ 0) (hk : (nd C₁).kind ≠ kindContainer) (hv : (nd C₁).kind = kindVector) :
    RunPair C₁ C₂ 0x11c2 (V0' C₁) (V0' C₂) (M0 C₁) (M0 C₂) 0x1260 (V20 C₁) (V20 C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (st0 C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (st0 C₂) mem) := by
  have hp₂ : (sl C₂).form = formPlace := by rw [Agree2.sl g₁ h]; exact hp
  have hs₂ : (nd C₂).sszSize ≠ 0 := by rw [Agree2.nd g₁ h]; exact hs
  have hk₂ : (nd C₂).kind ≠ kindContainer := by rw [Agree2.nd g₁ h]; exact hk
  have hv₂ : (nd C₂).kind = kindVector := by rw [Agree2.nd g₁ h]; exact hv
  have r₁ := pre20_acc g₁ hp hs hk hv
  have r₂ := pre20_acc g₂ hp₂ hs₂ hk₂ hv₂
  have hA : pre20_acc_A (C := C₂) = pre20_acc_A (C := C₁) := by
    unfold pre20_acc_A; simp only [h.base, agr_node h]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_pre30p (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace)
    (hs : (nd C₁).sszSize = 0) :
    RunPair C₁ C₂ 0x11c2 (V0' C₁) (V0' C₂) (M0 C₁) (M0 C₂) 0x12a8 (V30 C₁) (V30 C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (stA C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (stA C₂) mem) := by
  have hp₂ : (sl C₂).form = formPlace := by rw [Agree2.sl g₁ h]; exact hp
  have hs₂ : (nd C₂).sszSize = 0 := by rw [Agree2.nd g₁ h]; exact hs
  have r₁ := pre30p_acc g₁ hp hs
  have r₂ := pre30p_acc g₂ hp₂ hs₂
  have hA : pre30p_acc_A (C := C₂) = pre30p_acc_A (C := C₁) := by
    unfold pre30p_acc_A; simp only [h.base, agr_node h]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_pre30n (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form ≠ formPlace)
    (hk : (nd C₁).kind ≠ kindContainer) :
    RunPair C₁ C₂ 0x11c2 (V0' C₁) (V0' C₂) (M0 C₁) (M0 C₂) 0x12a8 (V30 C₁) (V30 C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (stA C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (stA C₂) mem) := by
  have hp₂ : (sl C₂).form ≠ formPlace := by rw [Agree2.sl g₁ h]; exact hp
  have hk₂ : (nd C₂).kind ≠ kindContainer := by rw [Agree2.nd g₁ h]; exact hk
  have r₁ := pre30n_acc g₁ hp hk
  have r₂ := pre30n_acc g₂ hp₂ hk₂
  have hA : pre30n_acc_A (C := C₂) = pre30n_acc_A (C := C₁) := by
    unfold pre30n_acc_A; simp only [h.base, agr_node h, Agree2.cur h]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_pre40p (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace)
    (hs : (nd C₁).sszSize ≠ 0) (hk : (nd C₁).kind = kindContainer) :
    RunPair C₁ C₂ 0x11c2 (V0' C₁) (V0' C₂) (M0 C₁) (M0 C₂) 0x1428 (V40 C₁) (V40 C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (stA C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (stA C₂) mem) := by
  have hp₂ : (sl C₂).form = formPlace := by rw [Agree2.sl g₁ h]; exact hp
  have hs₂ : (nd C₂).sszSize ≠ 0 := by rw [Agree2.nd g₁ h]; exact hs
  have hk₂ : (nd C₂).kind = kindContainer := by rw [Agree2.nd g₁ h]; exact hk
  have r₁ := pre40p_acc g₁ hp hs hk
  have r₂ := pre40p_acc g₂ hp₂ hs₂ hk₂
  have hA : pre40p_acc_A (C := C₂) = pre40p_acc_A (C := C₁) := by
    unfold pre40p_acc_A; simp only [h.base, agr_node h]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_pre40n (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form ≠ formPlace)
    (hk : (nd C₁).kind = kindContainer) :
    RunPair C₁ C₂ 0x11c2 (V0' C₁) (V0' C₂) (M0 C₁) (M0 C₂) 0x1428 (V40 C₁) (V40 C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (stA C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (stA C₂) mem) := by
  have hp₂ : (sl C₂).form ≠ formPlace := by rw [Agree2.sl g₁ h]; exact hp
  have hk₂ : (nd C₂).kind = kindContainer := by rw [Agree2.nd g₁ h]; exact hk
  have r₁ := pre40n_acc g₁ hp hk
  have r₂ := pre40n_acc g₂ hp₂ hk₂
  have hA : pre40n_acc_A (C := C₂) = pre40n_acc_A (C := C₁) := by
    unfold pre40n_acc_A; simp only [h.base, agr_node h, Agree2.cur h]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_preLeaf (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace)
    (hs : (nd C₁).sszSize ≠ 0) (hk : (nd C₁).kind ≠ kindContainer) (hv : (nd C₁).kind ≠ kindVector) :
    RunPair C₁ C₂ 0x11c2 (V0' C₁) (V0' C₂) (M0 C₁) (M0 C₂) 0x11f0 (V3 C₁) (V3 C₂) (M0 C₁) (M0 C₂) := by
  have hp₂ : (sl C₂).form = formPlace := by rw [Agree2.sl g₁ h]; exact hp
  have hs₂ : (nd C₂).sszSize ≠ 0 := by rw [Agree2.nd g₁ h]; exact hs
  have hk₂ : (nd C₂).kind ≠ kindContainer := by rw [Agree2.nd g₁ h]; exact hk
  have hv₂ : (nd C₂).kind ≠ kindVector := by rw [Agree2.nd g₁ h]; exact hv
  have r₁ := preLeaf_acc g₁ hp hs hk hv
  have r₂ := preLeaf_acc g₂ hp₂ hs₂ hk₂ hv₂
  have hA : preLeaf_acc_A (C := C₂) = preLeaf_acc_A (C := C₁) := by
    unfold preLeaf_acc_A; simp only [h.base, agr_node h]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

end

end Ssz.RISCV64.ssz_decode_value.Pub
