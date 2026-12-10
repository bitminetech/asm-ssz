import SszProofs.RISCV64.ssz_decode_value.PathA4

/-! The leaf checks from 0x15b0 (labels 201 to 204), block by block. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- At 0x15c0: `t2 = pos`, `t4 = ctx.end`, `t3 = ctx.end − pos`. -/
def W2 (C : Call) : Regs :=
  Function.update (Function.update (Function.update (V3 C) 7 (some (ofN (st0 C).pos))) 29
    (some (ofN (endAddr C.m C.a)))) 28 (some (ofN (endAddr C.m C.a - (st0 C).pos)))

/-- From 0x15c4, after `add t3, t2, t1`: `t3 = pos + ssz_size`. -/
def W3 (C : Call) : Regs := Function.update (W2 C) 28 (some (ofN ((st0 C).pos + (nd C).sszSize)))

def W4 (C : Call) : Regs := Function.update (W3 C) 30 (some 2)
def W5 (C : Call) : Regs := Function.update (W4 C) 30 (some 5)
def W6 (C : Call) : Regs :=
  Function.update (Function.update (W5 C) 30 (some (ofN (nd C).length))) 30 (some (ofN ((nd C).length % 8)))

/-- The last byte shifted by `length mod 8`. -/
def padV (C : Call) : Nat :=
  (C.m (ofN ((st0 C).pos + (nd C).sszSize - 1))).toNat >>> ((nd C).length % 8)

def W7 (C : Call) : Regs :=
  Function.update (Function.update (W6 C) 31 (some ((C.m (ofN ((st0 C).pos + (nd C).sszSize - 1))).zeroExtend 64)))
    31 (some (ofN (padV C)))

section
variable {C : Call} (g : Good C)
include g

theorem keepV3 : ∀ x v, viewOk C x = some v → V3 C x = some v := by unfold viewOk keep; wkr
theorem keepW7 : ∀ x v, viewOk C x = some v → W7 C x = some v := by unfold viewOk keep; wkr
theorem keepW2 : ∀ x v, viewOk C x = some v → W2 C x = some v := by unfold viewOk keep; wkr
theorem keepW3 : ∀ x v, viewOk C x = some v → W3 C x = some v := by unfold viewOk keep; wkr
theorem keepW4 : ∀ x v, viewOk C x = some v → Function.update (Function.update (W4 C) 30
    (some ((C.m (ofN (st0 C).pos)).zeroExtend 64))) 31 (some 1) x = some v := by unfold viewOk keep; wkr

theorem leafScope (h1 : scope C.m C.a ≠ (nd C).sszSize) :
    RunC C 0x15b0 (V3 C) (M0 C) 0x1cbe (viewErr C 2) (Frm C) 3 := by
  have hsp := span_ge
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := V3 C) (M := M0 C) (T := 0x1c84)
    (vx := ofN (scope C.m C.a)) (vy := ofN (nd C).sszSize) at_70 (by omega) (by decide) rfl rfl
    (by rw [tk_ne g.scopeLt g.bounds.1]; simp [h1]) (pcAdd (k := 0x6d4) rfl))
  exact R1.trans (refuse (N := 0x1c84) (c := 2) at_744 at_746 (pcAdd (k := 0x38) rfl) (by omega) (by decide)
    (keepV3 g) (fun mem h => h.1))

theorem leafPre (h1 : scope C.m C.a = (nd C).sszSize) :
    RunC C 0x15b0 (V3 C) (M0 C) 0x15c0 (W2 C) (M0 C) 4 := by
  have hsp := span_ge
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := V3 C) (M := M0 C)
    (vx := ofN (scope C.m C.a)) (vy := ofN (nd C).sszSize) at_70 (by omega) (by decide) rfl rfl
    (by rw [tk_ne g.scopeLt g.bounds.1]; simp [h1]))
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (st0 C).pos) at_74 (by omega) (by decide)
    (by decide) rfl (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide))
    (fun mem h => by rw [add0]; exact h.2.pos)) (by have := g.qCur (k := 0) (by decide) false; simpa using this))
  have R3 := RunC.snoc R2 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (endAddr C.m C.a)) at_78 (by omega)
    (by decide) (by decide) rfl (g.ctxAl (k := 24) (by decide) (by decide)) (g.roR (g.ctxRO (k := 24) (by decide)))
    (fun mem h => g.endRd h.1)) (g.roQ (g.ctxRO (k := 24) (by decide))))
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.sub (vx := ofN (endAddr C.m C.a)) (vy := ofN (st0 C).pos)
    (val := ofN (endAddr C.m C.a - (st0 C).pos)) at_7c (by omega) (by decide) (by decide) (by simp) (by simp)
    (sub_ofN (by have : (st0 C).pos = pos C.m C.a := rfl; omega) (by omega))))
  exact R4

theorem leafTrunc (h2 : endAddr C.m C.a < (st0 C).pos + (nd C).sszSize) :
    RunC C 0x15c0 (W2 C) (M0 C) 0x1cbe (viewErr C 5) (Frm C) 3 := by
  have hsp := span_ge
  have hS := g.bounds.1
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  have hP0 : (st0 C).pos = pos C.m C.a := rfl
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := W2 C) (M := M0 C) (T := 0x1c88)
    (vx := ofN (endAddr C.m C.a - (st0 C).pos)) (vy := ofN (nd C).sszSize) at_80 (by omega) (by decide)
    (by simp [W2]) (by first | rfl | simp [W2, V3, V2, V1])
    (by rw [tk_ltu (by omega) hS]; simp only [decide_eq_true_eq]; omega) (pcAdd (k := 0x6c8) rfl))
  exact R1.trans (refuse (N := 0x1c88) (c := 5) at_748 at_74a (pcAdd (k := 0x34) rfl) (by omega) (by decide)
    (keepW2 g) (fun mem h => h.1))

theorem leafPre2 (h2 : ¬endAddr C.m C.a < (st0 C).pos + (nd C).sszSize) :
    RunC C 0x15c0 (W2 C) (M0 C) 0x15ca (W4 C) (M0 C) 3 := by
  have hsp := span_ge
  have hS := g.bounds.1
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  have hP0 : (st0 C).pos = pos C.m C.a := rfl
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := W2 C) (M := M0 C)
    (vx := ofN (endAddr C.m C.a - (st0 C).pos)) (vy := ofN (nd C).sszSize) at_80 (by omega) (by decide)
    (by simp [W2]) (by first | rfl | simp [W2, V3, V2, V1])
    (by rw [tk_ltu (by omega) hS]; simp only [decide_eq_false_iff_not]; omega))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.add (vx := ofN (st0 C).pos) (vy := ofN (nd C).sszSize)
    (val := ofN ((st0 C).pos + (nd C).sszSize)) at_84 (by omega) (by decide) (by decide) (by simp [W2])
    (by first | rfl | simp [W2, V3, V2, V1]) (addN _ _)))
  exact RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.li at_88 (by omega) (by decide) (by decide)))

/-- A boolean byte above 1: label 203. -/
theorem boolBad (hb : (nd C).kind = kindBoolean) (hs : (nd C).sszSize ≠ 0)
    (hPS : (st0 C).pos + (nd C).sszSize ≤ endAddr C.m C.a) (h3 : 1 < (byteAt C.m (st0 C).pos).toNat) :
    RunC C 0x15ca (W4 C) (M0 C) 0x1cbe (viewErr C 16) (Frm C) 6 := by
  have hsp := span_ge
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  have hP : (st0 C).pos < endAddr C.m C.a := by omega
  have hP0 : pos C.m C.a ≤ (st0 C).pos := le_refl _
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := W4 C) (M := M0 C)
    (vx := ofN (nd C).kind) (vy := ofN 2) at_8a (by omega) (by decide) rfl rfl
    (by rw [tk_ne g.kindLt (by decide), hb]; rfl))
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.lbu (vb := ofN (st0 C).pos) (val := (C.m (ofN (st0 C).pos)).zeroExtend 64) at_8e
    (by omega) (by decide) (by decide) (by simp [W4, W3, W2]) (by rw [add0]; exact g.encR1 hP0 hP)
    (fun mem h => by rw [add0, g.encRd h.1 hP0 hP])) (by rw [add0]; exact g.encQ hP0 hP))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.li at_92 (by omega) (by decide) (by decide)))
  have hb8 := (C.m (ofN (st0 C).pos)).isLt
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c8c) (vx := ofN 1)
    (vy := (C.m (ofN (st0 C).pos)).zeroExtend 64) at_94 (by omega) (by decide) (by simp) (by simp)
    (by rw [ze_ofN, tk_ltu (by decide) (by omega)]; simp only [decide_eq_true_eq]; exact h3)
    (pcAdd (k := 0x6b8) rfl)))
  exact R4.trans (refuse (N := 0x1c8c) (c := 16) at_74c at_74e (pcAdd (k := 0x30) rfl) (by omega) (by decide)
    (keepW4 g) (fun mem h => h.1))

/-- A boolean byte 0 or 1: to the copy. -/
theorem boolOk (hb : (nd C).kind = kindBoolean) (hs : (nd C).sszSize ≠ 0)
    (hPS : (st0 C).pos + (nd C).sszSize ≤ endAddr C.m C.a) (h3 : ¬1 < (byteAt C.m (st0 C).pos).toNat) :
    RunC C 0x15ca (W4 C) (M0 C) 0x15f8 (VC C) (M0 C) 5 := by
  have hsp := span_ge
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  have hP : (st0 C).pos < endAddr C.m C.a := by omega
  have hP0 : pos C.m C.a ≤ (st0 C).pos := le_refl _
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := W4 C) (M := M0 C)
    (vx := ofN (nd C).kind) (vy := ofN 2) at_8a (by omega) (by decide) rfl rfl
    (by rw [tk_ne g.kindLt (by decide), hb]; rfl))
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.lbu (vb := ofN (st0 C).pos) (val := (C.m (ofN (st0 C).pos)).zeroExtend 64) at_8e
    (by omega) (by decide) (by decide) (by simp [W4, W3, W2]) (by rw [add0]; exact g.encR1 hP0 hP)
    (fun mem h => by rw [add0, g.encRd h.1 hP0 hP])) (by rw [add0]; exact g.encQ hP0 hP))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.li at_92 (by omega) (by decide) (by decide)))
  have hb8 := (C.m (ofN (st0 C).pos)).isLt
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.brF (vx := ofN 1)
    (vy := (C.m (ofN (st0 C).pos)).zeroExtend 64) at_94 (by omega) (by decide) (by simp) (by simp)
    (by rw [ze_ofN, tk_ltu (by decide) (by omega)]; simp only [decide_eq_false_iff_not]; exact h3)))
  have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.jump (T := 0x15f8) at_98 (by omega) (by decide)
    (pcAdd (k := 0x20) rfl)))
  exact R5.mono (fun _ _ h => h) (fun _ h => h) (by unfold VC keep; wkr) (fun _ h => h)

/-- Not a boolean: to the bit vector test (0x15dc). -/
theorem notBool (hb : (nd C).kind ≠ kindBoolean) : RunC C 0x15ca (W4 C) (M0 C) 0x15dc (W5 C) (M0 C) 2 := by
  have hsp := span_ge
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := W4 C) (M := M0 C) (T := 0x15da)
    (vx := ofN (nd C).kind) (vy := ofN 2) at_8a (by omega) (by decide) rfl rfl
    (by rw [tk_ne g.kindLt (by decide)]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hb)
    (pcAdd (k := 0x10) rfl))
  exact RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.li at_9a (by omega) (by decide) (by decide)))

/-- Neither boolean nor bit vector: to the copy. -/
theorem notBV (hbv : (nd C).kind ≠ kindBitVector) : RunC C 0x15dc (W5 C) (M0 C) 0x15f8 (VC C) (M0 C) 1 := by
  have hsp := span_ge
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := W5 C) (M := M0 C) (T := 0x15f8)
    (vx := ofN (nd C).kind) (vy := ofN 5) at_9c (by omega) (by decide) rfl rfl
    (by rw [tk_ne g.kindLt (by decide)]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hbv)
    (pcAdd (k := 0x1c) rfl))
  exact R1.mono (fun _ _ h => h) (fun _ h => h) (by unfold VC keep; wkr) (fun _ h => h)

/-- A bit vector: `length mod 8` (0x15dc..0x15e8). -/
theorem bvPre (hbv : (nd C).kind = kindBitVector) : RunC C 0x15dc (W5 C) (M0 C) 0x15e8 (W6 C) (M0 C) 3 := by
  have hsp := span_ge
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := W5 C) (M := M0 C)
    (vx := ofN (nd C).kind) (vy := ofN 5) at_9c (by omega) (by decide) rfl rfl
    (by rw [tk_ne g.kindLt (by decide), hbv]; rfl))
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (nd C).length) at_a0 (by omega)
    (by decide) (by decide) rfl (g.argAl (k := 8) (by decide) (by decide))
    (g.roR (g.argRO (k := 8) (by decide)))
    (fun mem h => by rw [g.lengthEq]; exact g.ndRd h.1 (k := 8) (by decide)))
    (g.roQ (g.argRO (k := 8) (by decide))))
  exact RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.andi (vx := ofN (nd C).length) at_a4 (by omega) (by decide)
    (by decide) (by simp) (andi7 _ g.lengthLt)))

theorem bvZero (h4 : (nd C).length % 8 = 0) : RunC C 0x15e8 (W6 C) (M0 C) 0x15f8 (VC C) (M0 C) 1 := by
  have hsp := span_ge
  have R1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (W6 C) 0 (some 0))
    (M := M0 C) (T := 0x15f8) (vx := ofN ((nd C).length % 8)) (vy := 0) at_a8 (by omega) (by decide)
    (by simp [W6]) (by simp) (by rw [h4]; decide) (pcAdd (k := 0x10) rfl)))
  exact R1.mono (fun _ _ h => h) (fun _ h => h) (by unfold VC keep; wkr) (fun _ h => h)

theorem bvTail (hs : (nd C).sszSize ≠ 0) (hPS : (st0 C).pos + (nd C).sszSize ≤ endAddr C.m C.a)
    (h4 : (nd C).length % 8 ≠ 0) : RunC C 0x15e8 (W6 C) (M0 C) 0x15f4 (W7 C) (M0 C) 3 := by
  have hsp := span_ge
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  have hl : (st0 C).pos + (nd C).sszSize - 1 < endAddr C.m C.a := by omega
  have hl0 : pos C.m C.a ≤ (st0 C).pos + (nd C).sszSize - 1 := by have hP0 : (st0 C).pos = pos C.m C.a := rfl; omega
  have ea : ofN ((st0 C).pos + (nd C).sszSize) + 0xffffffffffffffff = ofN ((st0 C).pos + (nd C).sszSize - 1) :=
    decN (by omega) (by have hP0 : (st0 C).pos = pos C.m C.a := rfl; omega)
  have R1 := (RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (W6 C) 0 (some 0))
    (M := M0 C) (vx := ofN ((nd C).length % 8)) (vy := 0) at_a8 (by omega) (by decide)
    (by simp [W6]) (by simp)
    (by rw [o0, tk_eq (by omega) (by decide)]; simp only [decide_eq_false_iff_not]; exact h4)))).mono
    (fun _ _ h => h) (fun _ h => h) (upd_keep (R := W6 C) rfl) (fun _ h => h)
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.lbu
    (vb := ofN ((st0 C).pos + (nd C).sszSize)) (val := (C.m (ofN ((st0 C).pos + (nd C).sszSize - 1))).zeroExtend 64) at_ac
    (by omega) (by decide) (by decide) (by simp [W6, W5, W4, W3, W2]) (by rw [ea]; exact g.encR1 hl0 hl)
    (fun mem h => by rw [ea, g.encRd h.1 hl0 hl])) (by rw [ea]; exact g.encQ hl0 hl))
  exact RunC.snoc R2 (RunC.f1 (E_srl (vx := (C.m (ofN ((st0 C).pos + (nd C).sszSize - 1))).zeroExtend 64)
    (vy := ofN ((nd C).length % 8)) (val := ofN (padV C)) at_b0 (by omega) (by decide) (by decide)
    (by simp) (by simp [W6]) (srl_val _ (by omega))))

theorem padLt : padV C < 2 ^ 64 := by
  unfold padV
  have := (C.m (ofN ((st0 C).pos + (nd C).sszSize - 1))).isLt
  have : (C.m (ofN ((st0 C).pos + (nd C).sszSize - 1))).toNat >>> ((nd C).length % 8) ≤
    (C.m (ofN ((st0 C).pos + (nd C).sszSize - 1))).toNat := Nat.shiftRight_le _ _
  omega

theorem bvBad (h5 : padV C ≠ 0) : RunC C 0x15f4 (W7 C) (M0 C) 0x1cbe (viewErr C 15) (Frm C) 3 := by
  have hsp := span_ge
  have R1 := (RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (W7 C) 0 (some 0))
    (M := M0 C) (T := 0x1c90) (vx := ofN (padV C)) (vy := 0) at_b4 (by omega) (by decide)
    (by simp [W7]) (by simp)
    (by rw [o0, tk_ne (padLt g) (by decide)]; simp [h5]) (pcAdd (k := 0x69c) rfl))))
  exact R1.trans (refuse (N := 0x1c90) (c := 15) at_750 at_752 (pcAdd (k := 0x2c) rfl) (by omega) (by decide)
    (fun x v h => by
      have := keepW7 g x v h
      exact upd_keep (R := W7 C) rfl x v this) (fun mem h => h.1))

theorem bvOk (h5 : padV C = 0) : RunC C 0x15f4 (W7 C) (M0 C) 0x15f8 (VC C) (M0 C) 1 := by
  have hsp := span_ge
  have R1 := (RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (W7 C) 0 (some 0))
    (M := M0 C) (vx := ofN (padV C)) (vy := 0) at_b4 (by omega) (by decide)
    (by simp [W7]) (by simp) (by rw [h5]; decide))))
  exact R1.mono (fun _ _ h => h) (fun _ h => h) (by unfold VC keep; wkr) (fun _ h => h)

end

end Ssz.RISCV64.ssz_decode_value
