import SszProofs.RISCV64.ssz_decode_value.PathE2

/-! Group E, label 50 for fixed-size elements (0x1a12 → 0x1a2e): the empty part (label 55),
the `divu`/`remu` of the scope, `SCOPE_UNDIVIDED` (209) and `LIMIT` (205). The rest is the
continuation `EFix` (from 0x1a2e: `WRITE_PARTREF`, `cursor.next`, the element loop 52 with
its calls); label 55 is the continuation `E55`. -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The walk verdict at label 50. -/
def vE (C : Call) : Except Nat DState :=
  decElems (D C.m C.a) C.m (childOf C) (nd C) (rA C) (bA C) (scope C.m C.a) (endAddr C.m C.a) (stA C)

/-- The state after an empty part (label 55). -/
def st55 (C : Call) : DState := (stA C).store (partRefWrite (rA C) (stA C).next (bA C) 0)

/-- **Label 55** (0x1a86): `WRITE_PARTREF (next, 0)`, then `j 288`. -/
def E55 (C : Call) : Prop :=
  RunC C 0x1a86 (VE C) (ME C) 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C (st55 C) mem) 7

/-- The entry count of a part of fixed-size elements. -/
def cnt (C : Call) : Nat := scope C.m C.a / (en C).sszSize

/-- The walk verdict after the checks of label 50 (fixed-size elements). -/
def fixV (C : Call) : Except Nat DState :=
  decFixedEntries (childOf C) (nd C).element (cnt C) (stA C).next (en C).memSize (bA C) (en C).sszSize
    { (stA C).store (partRefWrite (rA C) (stA C).next (bA C) (cnt C)) with
      next := (stA C).next + roundUp8 ((en C).memSize * cnt C) }

/-- The view at 0x1a2e: s9 the entry count. -/
def VF (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN (nd C).kind), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (25, ofN (cnt C))])

/-- **0x1a2e**: fixed-size elements after the checks: `WRITE_PARTREF`, `cursor.next`, loop 52. -/
def EFix (C : Call) : Prop :=
  (en C).sszSize ≠ 0 → scope C.m C.a ≠ 0 → scope C.m C.a % (en C).sszSize = 0 → cnt C ≤ (nd C).length →
    OutcomeP C 0x1a2e (VF C) (ME C) (fixV C) (kL C - 100)

theorem vE_55 {C : Call} (h : (en C).sszSize ≠ 0) (h0 : scope C.m C.a = 0) : vE C = .ok (st55 C) := by
  unfold vE decElems st55
  simp only
  rw [if_pos h, if_pos h0]

theorem vE_209 {C : Call} (h : (en C).sszSize ≠ 0) (h0 : scope C.m C.a ≠ 0)
    (hm : scope C.m C.a % (en C).sszSize ≠ 0) : vE C = .error Status.SCOPE_UNDIVIDED := by
  unfold vE decElems
  simp only
  rw [if_pos h, if_neg h0, if_pos hm]

theorem vE_205 {C : Call} (h : (en C).sszSize ≠ 0) (h0 : scope C.m C.a ≠ 0)
    (hm : ¬scope C.m C.a % (en C).sszSize ≠ 0) (hl : (nd C).length < cnt C) : vE C = .error Status.LIMIT := by
  unfold vE decElems
  simp only
  rw [if_pos h, if_neg h0, if_neg hm, if_pos (show (nd C).length < scope C.m C.a / (en C).sszSize from hl)]

theorem vE_fix {C : Call} (h : (en C).sszSize ≠ 0) (h0 : scope C.m C.a ≠ 0)
    (hm : ¬scope C.m C.a % (en C).sszSize ≠ 0) (hl : ¬(nd C).length < cnt C) : vE C = fixV C := by
  unfold vE decElems
  simp only
  rw [if_pos h, if_neg h0, if_neg hm, if_neg (show ¬(nd C).length < scope C.m C.a / (en C).sszSize from hl)]
  rfl

section
variable {C : Call} (g : Good C)
include g

/-- Label 50, fixed-size elements: 0x1a12 → 0x1c62 / 0x1cbe from the two continuations. -/
theorem fix50 (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList)
    (hes : (en C).sszSize ≠ 0) (H55 : E55 C) (HF : EFix C) :
    OutcomeP C 0x1a12 (V50 C) (ME C) (vE C) (kL C - 50) := by
  have sp := span_ge
  have hkL := (Good.kLgeE g)
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have esl := (Good.eszLtE g) hs
  have scl := (Good.scopeLtE g) h30
  have S1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (V50 C) 0 (some 0)) (M := ME C)
    (vy := ofN 0) at_4d2 (by omega) (by decide) rfl rfl (by rw [tk_eq (by omega) (by decide)]; simpa using hes)))
  by_cases h0 : scope C.m C.a = 0
  · have S2 := RunC.snoc S1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1a86) (vy := ofN 0) at_4d6 (by omega)
      (by decide) rfl rfl (by rw [tk_eq (by omega) (by decide)]; simpa using h0) (by decide))))
    refine OutcomeP.ofC <| out_ok (vE_55 hes h0) ((S2.trans (RunC.mono H55 ?_ (fun _ h => h) (fun _ _ h => h) (fun _ h => h))).le (by omega))
    unfold VE keep; wkr
  · have S2 := RunC.snoc S1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_4d6 (by omega)
      (by decide) rfl rfl (by rw [tk_eq (by omega) (by decide)]; simpa using h0))))
    have S3 := RunC.snoc S2 (RunC.f1 (divu (val := ofN (cnt C)) at_4da (by omega) (by decide) (by decide) rfl rfl
      (by rw [divu_ofN (by omega) (by omega) hes]; rfl)))
    have S4 := RunC.snoc S3 (RunC.f1 (remu (val := ofN (scope C.m C.a % (en C).sszSize)) at_4de (by omega)
      (by decide) (by decide) rfl rfl (remu_ofN (by omega) (by omega) hes)))
    have rl : scope C.m C.a % (en C).sszSize < 2 ^ 64 := by
      have := Nat.mod_lt (scope C.m C.a) (Nat.pos_of_ne_zero hes); omega
    have cl : cnt C < 2 ^ 64 := by unfold cnt; have := Nat.div_le_self (scope C.m C.a) (en C).sszSize; omega
    by_cases hm : scope C.m C.a % (en C).sszSize ≠ 0
    · have S5 := RunC.snoc S4 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1ca4) (vy := ofN 0) at_4e2 (by omega)
        (by decide) rfl rfl (by rw [tk_ne rl (by decide)]; simpa using hm) (by decide))))
      refine OutcomeP.ofC <| out_err (vE_209 hes h0 hm) (by decide) ((S5.trans (r209 (by unfold KP keep; wkr) hM)).le (by omega))
    · have S5 := RunC.snoc S4 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_4e2 (by omega)
        (by decide) rfl rfl (by rw [tk_ne rl (by decide)]; simpa using hm))))
      have S6 := RunC.snoc S5 (ldArg g (k := 8) at_4e6 (by omega) (by decide) (by decide) rfl rfl (by decide)
        (by decide) hM)
      have ln : u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8) = (nd C).length := (nodeWords C _).1
      have ll : (nd C).length < 2 ^ 64 := by rw [← ln]; exact MerkleRec.u64_lt _ _
      by_cases hl : (nd C).length < cnt C
      · have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c94) at_4ea (by omega) (by decide) rfl rfl
          (by rw [ln, tk_ltu ll cl]; simpa using hl) (by decide)))
        refine OutcomeP.ofC <| out_err (vE_205 hes h0 hm hl) (by decide) ((S7.trans (r205 (by unfold KP keep; wkr) hM)).le (by omega))
      · have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.brF at_4ea (by omega) (by decide) rfl rfl
          (by rw [ln, tk_ltu ll cl]; simpa using hl)))
        have H := HF hes h0 (by simpa using hm) (by omega)
        rw [vE_fix hes h0 hm hl]
        refine ((OutcomeP.preE S7 (H.monoE ?_ (fun _ h => h))).leE (by omega))
        unfold VF keep; wkr

end

end Ssz.RISCV64.ssz_decode_value.PathE
