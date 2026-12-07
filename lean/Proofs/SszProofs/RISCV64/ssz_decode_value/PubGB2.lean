import SszProofs.RISCV64.ssz_decode_value.PathB10
import SszProofs.RISCV64.ssz_decode_value.PubA4

/-! Group B for two calls (public trace): what two agreeing calls share (`sB`, the last byte,
the bit count, the data size, the scan code) and the tactic `agr` that proves two access lists
equal. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_decode_value

set_option maxRecDepth 100000

section
variable {C₁ C₂ : Call}

theorem gbSB (g : Good C₁) (h : Agree2 C₁ C₂) : sB C₂ = sB C₁ := by
  unfold sB nxA
  rw [Agree2.pos g h, Agree2.sl g h, Agree2.nd g h]
  by_cases hp : (sl C₁).form = formPlace
  · rw [if_neg (not_not.mpr hp), if_neg (not_not.mpr hp), Agree2.next g h hp]
  · rw [if_pos hp, if_pos hp]

/-- A byte of the encoding, at an address inside `[pos, end)`. -/
theorem gbByte (g : Good C₁) (h : Agree2 C₁ C₂) {x : Nat} (h1 : pos C₁.m C₁.a ≤ x)
    (h2 : x < endAddr C₁.m C₁.a) : byteAt C₂.m x = byteAt C₁.m x := by
  obtain ⟨-, -, hE⟩ := g.encFacts
  have hx : (addr x).toNat = x := by
    unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have := h.mem (addr x) (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hx]; exact h1, by rw [hx]; omega⟩))))
  unfold Ssz.Layout.byteAt
  rw [this]

theorem gbLast (g : Good C₁) (h : Agree2 C₁ C₂) (h0 : scope C₁.m C₁.a ≠ 0)
    (h2 : ¬endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) : lastB C₂ = lastB C₁ := by
  have hP := sB_pos C₁
  unfold lastB
  rw [gbSB g h, Agree2.scope g h]
  exact gbByte g h (by omega) (by omega)

theorem gbD (g : Good C₁) (h : Agree2 C₁ C₂) (h0 : scope C₁.m C₁.a ≠ 0)
    (h2 : ¬endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) : dB C₂ = dB C₁ := by
  unfold dB; rw [gbLast g h h0 h2]

theorem gbBits (g : Good C₁) (h : Agree2 C₁ C₂) (h0 : scope C₁.m C₁.a ≠ 0)
    (h2 : ¬endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) : bitsB C₂ = bitsB C₁ := by
  unfold bitsB; rw [gbD g h h0 h2, Agree2.scope g h]

theorem gbData (g : Good C₁) (h : Agree2 C₁ C₂) (h0 : scope C₁.m C₁.a ≠ 0)
    (h2 : ¬endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) : dataB C₂ = dataB C₁ := by
  unfold dataB; rw [gbBits g h h0 h2]

theorem gbScan (g : Good C₁) (h : Agree2 C₁ C₂)
    (h2 : ¬endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) : scanCode C₂ = scanCode C₁ := by
  have hP := sB_pos C₁
  have hb : ∀ k < scope C₁.m C₁.a, byteAt C₂.m ((sB C₁).pos + k) = byteAt C₁.m ((sB C₁).pos + k) :=
    fun k hk => gbByte g h (by omega) (by omega)
  unfold scanCode
  rw [gbSB g h, Agree2.scope g h]
  by_cases c : ∀ k < scope C₁.m C₁.a, (byteAt C₁.m ((sB C₁).pos + k)).toNat = 0
  · rw [if_pos (List.all_eq_true.mpr fun k hk => by
        have := c k (List.mem_range.mp hk); simp [hb k (List.mem_range.mp hk), this]),
      if_pos (List.all_eq_true.mpr fun k hk => by
        have := c k (List.mem_range.mp hk); simp [this])]
  · have c' : ¬((List.range (scope C₁.m C₁.a)).all
        (fun k => (byteAt C₁.m ((sB C₁).pos + k)).toNat = 0) = true) := fun hh =>
      c fun k hk => by have := List.all_eq_true.mp hh k (List.mem_range.mpr hk); simpa using this
    have c'' : ¬((List.range (scope C₁.m C₁.a)).all
        (fun k => (byteAt C₂.m ((sB C₁).pos + k)).toNat = 0) = true) := fun hh =>
      c' (List.all_eq_true.mpr fun k hk => by
        have := List.all_eq_true.mp hh k hk
        simpa [hb k (List.mem_range.mp hk)] using this)
    rw [if_neg c'', if_neg c']

end

/-- Two access lists of two agreeing calls: rewrite every number of call 2 to that of call 1. -/
macro "agr " g:term:max h:term:max : tactic =>
  `(tactic| simp only [($h).base, ($h).ctx, ($h).node, ($h).slot, ($h).cursor, ($h).desc, Agree2.sp1 $h,
    Agree2.cur $h, gbSB $g $h, Agree2.scope $g $h, Agree2.endAddr $g $h, Agree2.rA $g $h,
    Agree2.bA $g $h, Agree2.nd $g $h, Agree2.ctxWrite $g $h, Agree2.pos $g $h])

end Ssz.RISCV64.ssz_decode_value.Pub
