import SszProofs.RISCV64.ssz_decode_value.PathA5

/-! **Group A**: the leaf paths in full (`leafBody`) and the dispatch runs to labels 20, 30
and 40 (`a20`, `a30`, `a40`); `groupA : GroupA`. -/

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

/-- The leaf verdict. -/
def vL (C : Call) : Except Nat DState :=
  decLeaf C.m (nd C) (sl C).p (scope C.m C.a) (endAddr C.m C.a) (st0 C)

section
variable {C : Call} (g : Good C)
include g

/-- The leaf from 0x11f0: every check of `decLeaf` and the copy. -/
theorem leafOut (hs : (nd C).sszSize ≠ 0) (hin : inner C = vL C) :
    Outcome C 0x11f0 (V3 C) (M0 C) (vL C) (7 * (nd C).sszSize + 30) := by
  by_cases h1 : scope C.m C.a ≠ (nd C).sszSize
  · exact (Outcome.err (c := 2) (by unfold vL decLeaf; rw [if_pos h1]; rfl) (by decide)
      (leafScope g h1)).le (by omega)
  have h1' : scope C.m C.a = (nd C).sszSize := not_not.mp h1
  have P1 := leafPre g h1'
  by_cases h2 : endAddr C.m C.a < (st0 C).pos + (nd C).sszSize
  · exact (Outcome.err (c := 5) (by unfold vL decLeaf; rw [if_neg h1, if_pos h2]; rfl) (by decide)
      (P1.trans (leafTrunc g h2))).le (by omega)
  have hPS : (st0 C).pos + (nd C).sszSize ≤ endAddr C.m C.a := by omega
  have P2 := P1.trans (leafPre2 g h2)
  have okC : vL C = .ok (stL C) → RunC C 0x1238 (VC C) (M0 C) 0x18a2 (viewOk C)
      (fun mem => Frm C mem ∧ Cur C (stL C) mem) (7 * (nd C).sszSize + 8) :=
    fun hv => copy0 g hs (hin.trans hv) hPS
  by_cases hb : (nd C).kind = kindBoolean
  · by_cases h3 : 1 < (byteAt C.m (st0 C).pos).toNat
    · exact (Outcome.err (c := 16) (by unfold vL decLeaf; rw [if_neg h1, if_neg h2, if_pos ⟨hb, h3⟩]; rfl)
        (by decide) (P2.trans (boolBad g hb hs hPS h3))).le (by omega)
    · have hv : vL C = .ok (stL C) := by
        unfold vL decLeaf
        rw [if_neg h1, if_neg h2, if_neg (fun h => h3 h.2),
          if_neg (fun h => by rw [hb] at h; exact absurd h.1 (by decide))]
        rfl
      exact (Outcome.ok hv ((P2.trans (boolOk g hb hs hPS h3)).trans (okC hv))).le (by omega)
  have P3 := P2.trans (notBool g hb)
  by_cases hbv : (nd C).kind = kindBitVector
  · have P4 := P3.trans (bvPre g hbv)
    by_cases h4 : (nd C).length % 8 = 0
    · have hv : vL C = .ok (stL C) := by
        unfold vL decLeaf
        rw [if_neg h1, if_neg h2, if_neg (fun h => hb h.1), if_neg (fun h => h.2.1 h4)]
        rfl
      exact (Outcome.ok hv ((P4.trans (bvZero g h4)).trans (okC hv))).le (by omega)
    have P5 := P4.trans (bvTail g hs hPS h4)
    by_cases h5 : padV C ≠ 0
    · exact (Outcome.err (c := 15) (by
        unfold vL decLeaf
        rw [if_neg h1, if_neg h2, if_neg (fun h => hb h.1), if_pos ⟨hbv, h4, h5⟩]; rfl)
        (by decide) (P5.trans (bvBad g h5))).le (by omega)
    · have hv : vL C = .ok (stL C) := by
        unfold vL decLeaf
        rw [if_neg h1, if_neg h2, if_neg (fun h => hb h.1), if_neg (fun h => h5 h.2.2)]
        rfl
      exact (Outcome.ok hv ((P5.trans (bvOk g (not_not.mp h5))).trans (okC hv))).le (by omega)
  · have hv : vL C = .ok (stL C) := by
      unfold vL decLeaf
      rw [if_neg h1, if_neg h2, if_neg (fun h => hb h.1), if_neg (fun h => hbv h.1)]
      rfl
    exact (Outcome.ok hv ((P3.trans (notBV g hbv)).trans (okC hv))).le (by omega)

/-- **The leaf**: every path of `decLeaf` from 0x11c2. -/
theorem leafBody (h : IsLeaf C) : Body C (bodyBudget C) := by
  have hin : inner C = vL C := inner_leaf h
  obtain ⟨hp, hs, hk, hv⟩ := h
  apply body_of_outcome g
  rw [hin]
  have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x11f0 (V3 C) (M0 C) 7 :=
    ((((((placeHead g hp).trans (sizeLd g)).trans (sizeNZ g hs)).trans (li9 g)).trans (kindN9 g hk)).trans
      (li7 g)).trans (kindN7 g hv)
  have hS := g.bounds.1
  have hb := bodyBudget_ge C
  exact (Outcome.pre pre (leafOut g hs hin)).le (by omega)

/-- Label 20: the dispatch run. -/
theorem a20 (h : Is20 C) (ho : Out20 C (kL C)) : Body C (bodyBudget C) := by
  have hin := inner_20 h
  obtain ⟨hp, hs, hk, hv⟩ := h
  apply body_of_outcome g
  rw [hin]
  have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x1260 (V3 C) (M0 C) 7 :=
    ((((((placeHead g hp).trans (sizeLd g)).trans (sizeNZ g hs)).trans (li9 g)).trans (kindN9 g hk)).trans
      (li7 g)).trans (kind7 g hv)
  have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x1260 (V20 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 7 :=
    pre.mono (fun _ _ h => h) (fun _ h => h) (by unfold V20 keep V3 V2 V1; wkr) (fun _ h => h)
  have hb := bodyBudget_ge C
  exact (Outcome.pre pre' ho).le (by unfold kL; omega)

/-- Label 30: the dispatch runs (in place with `ssz_size` 0, or not in place). -/
theorem a30 (h : Is30 C) (ho : Out30 C (kL C)) : Body C (bodyBudget C) := by
  apply body_of_outcome g
  have hb := bodyBudget_ge C
  rcases h with ⟨hp, hs⟩ | ⟨hp, hk⟩
  · rw [inner_30p hp hs]
    have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x12a8 (V1 C) (M0 C) 3 :=
      ((placeHead g hp).trans (sizeLd g)).trans (sizeZ g hs)
    have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x12a8 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 3 := by
      refine pre.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
      · unfold V30; rw [rA_place hp, bA_place hp]; unfold keep V1; wkr
      · intro mem h; rw [stA_place hp]; exact h
    exact (Outcome.pre pre' ho).le (by unfold kL; omega)
  · rw [inner_30n hp hk]
    have hsp := span_ge
    have R1 := nonHead g hp
    have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.li at_50 (by omega) (by decide) (by decide)))
    have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (nd C).kind) (vy := ofN 9) at_52
      (by omega) (by decide) rfl rfl
      (by rw [tk_eq g.kindLt (by decide)]; simp only [decide_eq_false_iff_not]; exact hk)))
    have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN (sl C).p) at_56 (by omega) (by decide)
      (by decide) rfl))
    have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (sl C).p) (val := ofN ((sl C).p + 8)) at_58
      (by omega) (by decide) (by decide) rfl (addN _ 8)))
    have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.jump (T := 0x12a8) at_5a (by omega) (by decide)
      (pcAdd (k := 0xce) rfl)))
    have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x12a8 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 9 := by
      refine R6.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
      unfold V30; rw [rA_non hp, bA_non hp]; unfold keep VN; wkr
    exact (Outcome.pre pre' ho).le (by unfold kL; omega)

/-- Label 40: the dispatch runs (a container in place, or not in place). -/
theorem a40 (h : Is40 C) (ho : Out40 C (kL C)) : Body C (bodyBudget C) := by
  apply body_of_outcome g
  have hb := bodyBudget_ge C
  rcases h with ⟨hp, hs, hk⟩ | ⟨hp, hk⟩
  · rw [inner_40p hp hs hk]
    have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x1428 (V2 C) (M0 C) 5 :=
      ((((placeHead g hp).trans (sizeLd g)).trans (sizeNZ g hs)).trans (li9 g)).trans (kind9 g hk)
    have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x1428 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 5 := by
      refine pre.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
      · unfold V40 keep V2 V1; wkr
      · intro mem h; rw [stA_place hp]; exact h
    exact (Outcome.pre pre' ho).le (by unfold kL; omega)
  · rw [inner_40n hp hk]
    have hsp := span_ge
    have R1 := nonHead g hp
    have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.li at_50 (by omega) (by decide) (by decide)))
    have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1428) (vx := ofN (nd C).kind) (vy := ofN 9)
      at_52 (by omega) (by decide) rfl rfl (by rw [tk_eq g.kindLt (by decide), hk]; rfl)
      (pcAdd (k := 0x256) rfl)))
    have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x1428 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 6 := by
      refine R3.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
      unfold V40 keep VN; wkr
    exact (Outcome.pre pre' ho).le (by unfold kL; omega)

end

/-- **Group A**. -/
theorem groupA : GroupA := fun _ g => ⟨leafBody g, a20 g, a30 g, a40 g⟩

end Ssz.RISCV64.ssz_decode_value
