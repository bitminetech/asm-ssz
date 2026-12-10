import SszProofs.RISCV64.ssz_decode_value.PubGEb3

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

section
variable {C : Call} (g : Good C)
include g

theorem e55_u (hP : PartW C) :
    RunCU C 0x1a86 (VE C) (ME C) 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C (st55 C) mem) 7 := by
  have sp := span_ge
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have S1 := ldCurX g (R := VE C) (M := ME C) (k := 8) (val := ofN (stA C).next) at_546 (by omega) (by decide)
    (by decide) rfl rfl (by decide) (by decide) (fun mem h => h.2.next)
  have S2 := RunC.snoc S1 (ldCtxX g (k := 16) at_54a (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have cw : u64At C.m (C.a.ctx + 16) = ctxWrite C.m C.a.ctx := ctxWrite_eq C
  have cl : ctxWrite C.m C.a.ctx < 2 ^ 64 := by rw [← cw]; exact MerkleRec.u64_lt _ _
  by_cases h0 : ctxWrite C.m C.a.ctx = 0
  · have hw : writes C.m C.a = false := by
      cases e : writes C.m C.a
      · rfl
      · rw [g.writes_iff, h0] at e; exact absurd e (by decide)
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1a9e) (vy := ofN 0) at_54e (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cl (by decide)] <;> first | omega | simpa using h0) (by decide))))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1c62) at_55e (by omega) (by decide) (by decide)))
    refine (S4.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_).le (by omega)
    · unfold viewOk keep; wkr
    · intro mem ⟨F, cu⟩; exact ⟨F, Cur.measure cu hw _⟩
  · have h1 : ctxWrite C.m C.a.ctx = 1 := g.ctxW01.resolve_left h0
    have hw : writes C.m C.a = true := g.writes_iff.mpr h1
    obtain ⟨r8, hr, hreg, hbc, hc⟩ := hP hw
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_54e (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cl (by decide)] <;> first | omega | simp [h1]))))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.sub at_552 (by omega) (by decide) (by decide) rfl rfl rfl))
    obtain ⟨a0, w0, q0⟩ := prAcc g hw r8 hr hreg (j := 0) (by decide) (by decide)
    obtain ⟨a8, w8, q8⟩ := prAcc g hw r8 hr hreg (j := 8) (by decide) (by decide)
    have S5 := RunC.snoc S4 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => ∃ mem0, ME C mem0 ∧ mem = mem0.write64 (ofN (rA C) + 0x0) (ofN (stA C).next - ofN (bA C)))
      at_556 (by omega) (by decide) rfl rfl a0 w0 (fun mem h => ⟨mem, h, rfl⟩)) q0)
    have S6 := RunC.snoc S5 (RunC.f2 (ssz_encode_value.E.sdZ
      (M' := fun mem => Frm C mem ∧ Cur C (st55 C) mem)
      at_55a (by omega) (by decide) rfl a8 w8 (fun mem h => by
        obtain ⟨mem0, ⟨F, cu⟩, rfl⟩ := h
        exact prStore g F cu hw (n := 0) hr hreg hbc hc (by decide))) q8)
    have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1c62) at_55e (by omega) (by decide) (by decide)))
    refine S7.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
    unfold viewOk keep; wkr


theorem fixPre_u (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) (hP : PartW C)
    (hes : (en C).sszSize ≠ 0) (hlim : cnt C ≤ (nd C).length) :
    RunCU C 0x1a2e (VF C) (ME C) 0x1a5a (V52 C) (fun mem => Frm C mem ∧ Cur C (st52 C) mem) 12 := by
  have sp := span_ge
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have scl := Good.scopeLtE g h30
  have hel := Good.elemLtE g hs
  have cl : cnt C < 2 ^ 64 := by unfold cnt; have := Nat.div_le_self (scope C.m C.a) (en C).sszSize; omega
  have ms : u64At C.m ((D C.m C.a).nodeAddr (nd C).element + 32) = (en C).memSize := (nodeWords C _).2.2.2
  have msl : (en C).memSize < 2 ^ 64 := by rw [← ms]; exact MerkleRec.u64_lt _ _
  -- the tail from 0x1a46, after the `PartRef`
  have T : ∀ R : Regs, (∀ x v, V52 C x = some v → R x = some v) → R 24 = some (ofN (eAddr C)) →
      R 25 = some (ofN (cnt C)) → R 26 = some (ofN (stA C).next) → R 19 = some (cur C) →
      RunC C 0x1a46 R (fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) (cnt C))) mem)
        0x1a5a (V52 C) (fun mem => Frm C mem ∧ Cur C (st52 C) mem) 6 := by
    intro R hR r24 r25 r26 r19
    have S1 := ldNodeX g (R := R) (M := fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next
      (bA C) (cnt C))) mem) (j := (nd C).element) (k := 32) at_506 (by omega) (by decide) (by decide) hel r24 rfl
      (by decide) (by decide) (fun _ h => h.1)
    have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.mul (val := ofN ((en C).memSize * cnt C)) at_50a (by omega)
      (by decide) (by decide) rfl (by rw [Function.update_of_ne (by decide)]; exact r25)
      (by rw [ms, toNat_ofN_small msl, toNat_ofN_small cl])))
    have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.addi (val := ofN ((en C).memSize * cnt C) + 0x7) at_50e
      (by omega) (by decide) (by decide) rfl rfl))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.andi (val := ofN (roundUp8 ((en C).memSize * cnt C))) at_510
      (by omega) (by decide) (by decide) rfl (round8 _)))
    have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.add
      (val := ofN ((stA C).next + roundUp8 ((en C).memSize * cnt C))) at_514 (by omega) (by decide) (by decide) rfl
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact r26)
      (by rw [← BitVec.ofNat_add, Nat.add_comm])))
    have S6 := RunC.snoc S5 (RunC.f2 (ssz_encode_value.E.sd (M' := fun mem => Frm C mem ∧ Cur C (st52 C) mem) at_516
      (by omega) (by decide) (by simp only [Function.update_of_ne (show (19 : Reg) ≠ 7 by decide)]; exact r19) rfl (g.curAl (k := 8) (by decide) (by decide)) (g.curWr (k := 8) (by decide))
      (fun mem h => nextSt g h.1 h.2 (prApart g hP (cnt C)) _))
      (by have := g.qCur (k := 8) (by decide) true; simpa using this))
    refine S6.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
    intro x v hx
    by_cases e : x = 7
    · subst e; have h7 : V52 C 7 = none := rfl; rw [h7] at hx; cases hx
    · simp only [Function.update_of_ne e]
      exact hR x v hx
  have S1 := ldCurX g (R := VF C) (M := ME C) (k := 8) (val := ofN (stA C).next) at_4ee (by omega) (by decide)
    (by decide) rfl rfl (by decide) (by decide) (fun mem h => h.2.next)
  have S2 := RunC.snoc S1 (ldCtxX g (k := 16) at_4f2 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have cw : u64At C.m (C.a.ctx + 16) = ctxWrite C.m C.a.ctx := ctxWrite_eq C
  have cwl : ctxWrite C.m C.a.ctx < 2 ^ 64 := by rw [← cw]; exact MerkleRec.u64_lt _ _
  by_cases h0 : ctxWrite C.m C.a.ctx = 0
  · have hw : writes C.m C.a = false := by
      cases e : writes C.m C.a
      · rfl
      · rw [g.writes_iff, h0] at e; exact absurd e (by decide)
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1a46) (vy := ofN 0) at_4f6 (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cwl (by decide)] <;> first | omega | simpa using h0) (by decide))))
    have S3' := S3.mono (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h)
      (M0 := fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) (cnt C))) mem)
      (fun mem ⟨F, cu⟩ => ⟨F, Cur.measure cu hw _⟩)
    exact (S3'.trans (T _ (by unfold V52 keep; wkr) rfl rfl rfl rfl)).le (by omega)
  · have h1 : ctxWrite C.m C.a.ctx = 1 := g.ctxW01.resolve_left h0
    have hw : writes C.m C.a = true := g.writes_iff.mpr h1
    obtain ⟨r8, hr, hreg, hbc, hc⟩ := hP hw
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_4f6 (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cwl (by decide)] <;> first | omega | simp [h1]))))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.sub at_4fa (by omega) (by decide) (by decide) rfl rfl rfl))
    obtain ⟨a0, w0, q0⟩ := prAcc g hw r8 hr hreg (j := 0) (by decide) (by decide)
    obtain ⟨a8, w8, q8⟩ := prAcc g hw r8 hr hreg (j := 8) (by decide) (by decide)
    have S5 := RunC.snoc S4 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => ∃ mem0, ME C mem0 ∧ mem = mem0.write64 (ofN (rA C) + 0x0) (ofN (stA C).next - ofN (bA C)))
      at_4fe (by omega) (by decide) rfl rfl a0 w0 (fun mem h => ⟨mem, h, rfl⟩)) q0)
    have S6 := RunC.snoc S5 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) (cnt C))) mem)
      at_502 (by omega) (by decide) rfl rfl a8 w8 (fun mem h => by
        obtain ⟨mem0, ⟨F, cu⟩, rfl⟩ := h
        exact prStore g F cu hw hr hreg hbc hc cl)) q8)
    exact (S6.trans (T _ (by unfold V52 keep; wkr) rfl rfl rfl rfl)).le (by omega)


end

extract_lists e55_u as e55_acc
extract_lists fixPre_u as fixPre_acc

end Ssz.RISCV64.ssz_decode_value.PathE

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value.PathE

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

section
variable {C₁ C₂ : Call}

theorem pair_e55 (gp : GoodPair C₁ C₂) (hP₁ : PartW C₁) (hP₂ : PartW C₂) :
    RunPair C₁ C₂ 0x1a86 (VE C₁) (VE C₂) (ME C₁) (ME C₂) 0x1c62 (viewOk C₁) (viewOk C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (st55 C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (st55 C₁) mem) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hw := Agree2.ctxWrite g₁ h
  rw [Agree2.ctx h] at hw
  have r₁ := e55_acc g₁ hP₁
  have r₂ := e55_acc g₂ hP₂
  have hA : e55_acc_A (C := C₂) = e55_acc_A (C := C₁) := by
    unfold e55_acc_A
    simp only [h.base, Agree2.cur h, Agree2.ctx h, hw, Agree2.rA g₁ h]
  have hs : st55 C₂ = st55 C₁ := by
    unfold st55
    rw [Agree2.stA g₁ h, Agree2.rA g₁ h, Agree2.bA g₁ h]
  rw [hA, hs] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem eFixPair (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) (hP₁ : PartW C₁) (hP₂ : PartW C₂) :
    EFixPair C₁ C₂ := by
  intro hes h0 hm hl
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hw := Agree2.ctxWrite g₁ h
  rw [Agree2.ctx h] at hw
  have h30₂ := (Agree2.is30 g₁ h).mpr h30
  have hn := Agree2.nd g₁ h
  have hen := Agree2.en g₁ h hs
  have hs₂ : (nd C₂).kind = kindVector ∨ (nd C₂).kind = kindList := by rw [hn]; exact hs
  have hes₂ : (en C₂).sszSize ≠ 0 := by rw [hen]; exact hes
  have hl₂ : cnt C₂ ≤ (nd C₂).length := by rw [Agree2.cnt g₁ h hs, hn]; exact hl
  have r₁ := fixPre_acc g₁ h30 hs hP₁ hes hl
  have r₂ := fixPre_acc g₂ h30₂ hs₂ hP₂ hes₂ hl₂
  have hA : fixPre_acc_A (C := C₂) = fixPre_acc_A (C := C₁) := by
    unfold fixPre_acc_A
    simp only [h.base, Agree2.cur h, Agree2.ctx h, hw, Agree2.rA g₁ h, Agree2.eAddr g₁ h,
      Agree2.nodeAddr g₁ h, hn]
  rw [hA] at r₂
  exact OutcomePair.preB (RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2)
    (e52Pair gp h30 hs hP₁ hP₂ hes h0 hm hl)

end

end Ssz.RISCV64.ssz_decode_value.Pub
