import SszProofs.RISCV64.ssz_decode_value.PathB4

/-! Group B, `BitList` (label 33, 0x1714..0x174a): TRUNCATED, EMPTY_ENCODING, the last byte,
and the scan of a zero last byte (NO_DELIMITER or TRAILING_ZEROS). -/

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

/- Memory reads stay folded: a failing definitional check must not evaluate them. -/
attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

/-- The last byte of the encoding of the part. -/
def lastB (C : Call) : UInt8 := byteAt C.m ((sB C).pos + scope C.m C.a - 1)

/-- At 0x1726: `t5 = 6`, `t2 = pos`, `t4 = ctx.end`, `t3 = end - pos`. -/
def bX0 (C : Call) : Regs :=
  Function.update (Function.update (Function.update (Function.update (U2 C) 30 (some 6)) 7
    (some (ofN (sB C).pos))) 29 (some (ofN (endAddr C.m C.a)))) 28 (some (ofN (endAddr C.m C.a - (sB C).pos)))

/-- At 0x172e: `t3 = pos + scope`. -/
def bX1 (C : Call) : Regs := Function.update (bX0 C) 28 (some (ofN ((sB C).pos + scope C.m C.a)))

/-- At 0x1736: `t5` the last byte. -/
def bX2 (C : Call) : Regs := Function.update (bX1 C) 30 (some ((lastB C).toBitVec.zeroExtend 64))

/-- The scan at byte `j`. -/
def bY (C : Call) (j : Nat) : Regs := Function.update (bX2 C) 31 (some (ofN ((sB C).pos + j)))

/-- The status of the scan. -/
def scanCode (C : Call) : Nat :=
  if (List.range (scope C.m C.a)).all (fun k => (byteAt C.m ((sB C).pos + k)).toNat = 0) then 13 else 14

section
variable {C : Call} (g : Good C)
include g

theorem blsHead (hk : (nd C).kind = kindBitList) : RunC C 0x16a6 (U2 C) (MA C) 0x1726 (bX0 C) (MA C) 6 := by
  have hsp := span_ge
  obtain ⟨hPE, hlt, hE⟩ := g.encFacts
  have hP := sB_pos C
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := U2 C) (M := MA C) (T := 0x1714)
    (vx := ofN (nd C).kind) (vy := ofN 4) at_166 (by omega) (by decide) rfl rfl
    (by rw [tk_ne g.kindLt (by decide), hk]; rfl) (pcAdd (k := 0x6e) rfl))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.li at_1d4 (by omega) (by decide) (by decide)))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (nd C).kind) (vy := ofN 6) at_1d6
    (by omega) (by decide) rfl rfl (by rw [tk_ne g.kindLt (by decide), hk]; rfl)))
  have R4 := RunC.snoc R3 (RunC.f2 (ssz_encode_value.E.ld (vb := cur C) (val := ofN (sB C).pos) at_1da (by omega)
    (by decide) (by decide) rfl (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide))
    (fun mem h => by rw [add0]; exact h.2.pos)) (by have := g.qCur (k := 0) (by decide) false; simpa using this))
  have R5 := RunC.snoc R4 (RunC.f2 (ssz_encode_value.E.ld (vb := ofN C.a.ctx) (val := ofN (endAddr C.m C.a)) at_1de
    (by omega) (by decide) (by decide) rfl (g.ctxAl (k := 24) (by decide) (by decide))
    (g.roR (g.ctxRO (k := 24) (by decide))) (fun mem h => g.endRd h.1)) (g.roQ (g.ctxRO (k := 24) (by decide))))
  exact RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.sub (vx := ofN (endAddr C.m C.a)) (vy := ofN (sB C).pos)
    (val := ofN (endAddr C.m C.a - (sB C).pos)) at_1e2 (by omega) (by decide) (by decide) rfl rfl
    (sub_ofN (by omega) (by omega))))

theorem blsTrunc (h2 : endAddr C.m C.a < (sB C).pos + scope C.m C.a) :
    RunC C 0x1726 (bX0 C) (MA C) 0x1cbe (viewErr C 5) (Frm C) 3 := by
  have hsp := span_ge
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  have hP := sB_pos C
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := bX0 C) (M := MA C) (T := 0x1c88)
    (vx := ofN (endAddr C.m C.a - (sB C).pos)) (vy := ofN (scope C.m C.a)) at_1e6 (by omega) (by decide)
    rfl rfl
    (by rw [tk_ltu (by omega) g.scopeLt]; simp; omega) (pcAdd (k := 0x562) rfl))
  exact R1.trans (refuse (N := 0x1c88) (c := 5) at_748 at_74a (pcAdd (k := 0x34) rfl) (by omega) (by decide)
    (by unfold viewOk keep; wkrB) (fun mem h => h.1))

theorem blsNT (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) :
    RunC C 0x1726 (bX0 C) (MA C) 0x172e (bX1 C) (MA C) 2 := by
  have hsp := span_ge
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  have hP := sB_pos C
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := bX0 C) (M := MA C)
    (vx := ofN (endAddr C.m C.a - (sB C).pos)) (vy := ofN (scope C.m C.a)) at_1e6 (by omega) (by decide)
    rfl rfl
    (by rw [tk_ltu (by omega) g.scopeLt]; simp; omega))
  exact RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.add (vx := ofN (sB C).pos) (vy := ofN (scope C.m C.a))
    (val := ofN ((sB C).pos + scope C.m C.a)) at_1ea (by omega) (by decide) (by decide) rfl rfl (addN _ _)))

theorem blsEmpty (h0 : scope C.m C.a = 0) : RunC C 0x172e (bX1 C) (MA C) 0x1cbe (viewErr C 12) (Frm C) 3 := by
  have hsp := span_ge
  have R1 := (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (bX1 C) 0 (some 0))
    (M := MA C) (T := 0x1c98) (vx := ofN (scope C.m C.a)) (vy := 0) at_1ee (by omega) (by decide)
    rfl (by simp) (by rw [h0]; decide) (pcAdd (k := 0x56a) rfl))))
  exact R1.trans (refuse (N := 0x1c98) (c := 12) at_758 at_75a (pcAdd (k := 0x24) rfl) (by omega) (by decide)
    (fun x v h => upd_keep (R := bX1 C) rfl x v (by revert x v h; unfold viewOk keep; wkrB)) (fun mem h => h.1))

theorem blsLast (h30 : Is30 C) (hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a) (h0 : scope C.m C.a ≠ 0) :
    RunC C 0x172e (bX1 C) (MA C) 0x1736 (bX2 C) (MA C) 2 := by
  have hsp := span_ge
  have hP := sB_pos C
  have hPL := g.posLtB (by omega)
  have hl : (sB C).pos + scope C.m C.a - 1 < endAddr C.m C.a := by omega
  have hl0 : pos C.m C.a ≤ (sB C).pos + scope C.m C.a - 1 := by omega
  have ea : ofN ((sB C).pos + scope C.m C.a) + 0xffffffffffffffff = ofN ((sB C).pos + scope C.m C.a - 1) :=
    decN (by omega) hPL
  have R1 := (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (bX1 C) 0 (some 0))
    (M := MA C) (vx := ofN (scope C.m C.a)) (vy := 0) at_1ee (by omega) (by decide)
    rfl (by simp)
    (by simp only [Branch.taken, beq_eq_false_iff_ne, ne_eq]
        exact fun e => h0 (ofN_inj g.scopeLt (by decide) (e.trans o0)))))).mono
    (fun _ _ h => h) (fun _ h => h) (upd_keep (R := bX1 C) rfl) (fun _ h => h)
  exact RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.lbu (vb := ofN ((sB C).pos + scope C.m C.a))
    (val := (lastB C).toBitVec.zeroExtend 64) at_1f2 (by omega) (by decide) (by decide) rfl
    (by rw [ea]; exact g.encR1 hl0 hl) (fun mem h => by rw [ea, g.encRd h.1 hl0 hl]; rfl))
    (by rw [ea]; exact g.encQ hl0 hl))

/-- A zero last byte: to the scan (0x173c). -/
theorem blsZ (hl : (lastB C).toNat = 0) : RunC C 0x1736 (bX2 C) (MA C) 0x173c (bY C 0) (MA C) 2 := by
  have hsp := span_ge
  have R1 := (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (bX2 C) 0 (some 0))
    (M := MA C) (vx := (lastB C).toBitVec.zeroExtend 64) (vy := 0) at_1f6 (by omega) (by decide)
    rfl (by simp) (by rw [ze_ofN, show (lastB C).toBitVec.toNat = 0 from hl]; decide)))).mono
    (fun _ _ h => h) (fun _ h => h) (upd_keep (R := bX2 C) rfl) (fun _ h => h)
  exact RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN (sB C).pos) at_1fa (by omega) (by decide)
    (by decide) rfl))

theorem keepY (j : Nat) : ∀ x v, viewOk C x = some v → bY C j x = some v := by unfold viewOk keep; wkrB

/-- The scan from byte `j`: the first byte not 0 is TRAILING_ZEROS, none is NO_DELIMITER. -/
theorem scanLoop (h30 : Is30 C) (hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a) :
    ∀ k j, scope C.m C.a - j = k → j ≤ scope C.m C.a → (∀ i < j, (byteAt C.m ((sB C).pos + i)).toNat = 0) →
      RunC C 0x173c (bY C j) (MA C) 0x1cbe (viewErr C (scanCode C)) (Frm C) (4 * k + 7) := by
  have hsp := span_ge
  have hP := sB_pos C
  have hPL := g.posLtB (by omega)
  intro k
  induction k with
  | zero =>
    intro j hd hj hz
    have hjS : j = scope C.m C.a := by omega
    subst hjS
    have hc : scanCode C = 13 := by
      unfold scanCode
      rw [if_pos (List.all_eq_true.mpr fun k hk => by
        have := hz k (List.mem_range.mp hk); simp [this])]
    have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := bY C (scope C.m C.a)) (M := MA C) (T := 0x1c9c)
      (vx := ofN ((sB C).pos + scope C.m C.a)) (vy := ofN ((sB C).pos + scope C.m C.a)) at_1fc
      (by omega) (by decide) rfl rfl
      (by rw [tk_geu hPL hPL]; simp) (pcAdd (k := 0x560) rfl))
    rw [hc]
    exact (R1.trans (refuse (N := 0x1c9c) (c := 13) at_75c at_75e (pcAdd (k := 0x20) rfl) (by omega) (by decide)
      (keepY g _) (fun mem h => h.1))).le (by omega)
  | succ k ih =>
    intro j hd hj hz
    have hjS : j < scope C.m C.a := by omega
    have hr0 : pos C.m C.a ≤ (sB C).pos + j := by omega
    have hr1 : (sB C).pos + j < endAddr C.m C.a := by omega
    have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := bY C j) (M := MA C)
      (vx := ofN ((sB C).pos + j)) (vy := ofN ((sB C).pos + scope C.m C.a)) at_1fc
      (by omega) (by decide) rfl rfl
      (by rw [tk_geu (by omega) hPL]; simp; omega))
    have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.lbu (vb := ofN ((sB C).pos + j))
      (val := (C.m (ofN ((sB C).pos + j))).zeroExtend 64) at_200 (by omega) (by decide) (by decide)
      rfl (by rw [add0]; exact g.encR1 hr0 hr1)
      (fun mem h => by rw [add0, g.encRd h.1 hr0 hr1])) (by rw [add0]; exact g.encQ hr0 hr1))
    have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.addi (v := ofN ((sB C).pos + j))
      (val := ofN ((sB C).pos + (j + 1))) at_204 (by omega) (by decide) (by decide) rfl
      (by rw [← Nat.add_assoc]; exact addN _ 1)))
    have hb8 := (C.m (ofN ((sB C).pos + j))).isLt
    by_cases hb : (C.m (ofN ((sB C).pos + j))).toNat = 0
    · have R4 := RunC.snoc R3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x173c)
        (vx := (C.m (ofN ((sB C).pos + j))).zeroExtend 64) (vy := 0) at_206 (by omega) (by decide)
        (by simp) (by simp) (by rw [ze_ofN, hb]; decide) (by decide))))
      have R4' : RunC C 0x173c (bY C j) (MA C) 0x173c (bY C (j + 1)) (MA C) 4 := R4.mono (fun _ _ h => h) (fun _ h => h) (fun x v h => by
        unfold bY at h ⊢
        by_cases e0 : x = 0
        · subst e0; rw [Function.update_of_ne (by decide), show bX2 C 0 = none from rfl] at h; cases h
        rw [Function.update_of_ne e0]
        by_cases e31 : x = 31
        · subst e31; rw [Function.update_self] at h ⊢; exact h
        rw [Function.update_of_ne e31] at h ⊢
        by_cases e16 : x = 16
        · subst e16; rw [show bX2 C 16 = none from rfl] at h; cases h
        rw [Function.update_of_ne e16, Function.update_of_ne e31]; exact h) (fun _ h => h)
      exact (R4'.trans (ih (j + 1) (by omega) (by omega) (fun i hi => by
        by_cases e : i = j
        · subst e; exact hb
        · exact hz i (by omega)))).le (by omega)
    · have hc : scanCode C = 14 := by
        unfold scanCode
        rw [if_neg (fun h => hb (by
          have := List.all_eq_true.mp h j (List.mem_range.mpr hjS)
          simp only [decide_eq_true_eq] at this; exact this))]
      have R4 := RunC.snoc R3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF
        (vx := (C.m (ofN ((sB C).pos + j))).zeroExtend 64) (vy := 0) at_206 (by omega) (by decide)
        (by simp) (by simp)
        (by rw [ze_ofN]; simp only [Branch.taken, beq_eq_false_iff_ne, ne_eq]
            exact fun e => hb (ofN_inj (by omega) (by decide) (e.trans o0))))))
      have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1ca0) at_20a (by omega) (by decide)
        (pcAdd (k := 0x556) rfl)))
      rw [hc]
      exact (R5.trans (refuse (N := 0x1ca0) (c := 14) at_760 at_762 (pcAdd (k := 0x1c) rfl) (by omega) (by decide)
        (by unfold viewOk keep; wkrB) (fun mem h => h.1))).le (by omega)

end

end Ssz.RISCV64.ssz_decode_value
