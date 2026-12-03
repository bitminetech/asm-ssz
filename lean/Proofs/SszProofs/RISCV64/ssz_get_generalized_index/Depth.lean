import SszProofs.RISCV64.ssz_get_generalized_index.Len

/-! The tree depth loop `11:` of one position step. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 2000000

/-- The bit length of a number. -/
def bitlen (y : Nat) : Nat := if y = 0 then 0 else bitlen (y / 2) + 1
decreasing_by omega

theorem bitlen_pos {y : Nat} (h : y ≠ 0) : bitlen y = bitlen (y / 2) + 1 := by
  rw [bitlen, if_neg h]

theorem bitlen_eq (y : Nat) : bitlen y = if y = 0 then 0 else Nat.log2 y + 1 := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h : y = 0
    · subst h; rw [bitlen]; simp
    · rw [bitlen_pos h, ih _ (by omega), if_neg h]
      by_cases h2 : y / 2 = 0
      · rw [if_pos h2]
        have : y = 1 := by omega
        subst this; rfl
      · rw [if_neg h2, Nat.log2_def y, if_pos (by omega)]

theorem treeDepth_bitlen (c : Nat) : treeDepth c = bitlen (c - 1) := by
  rw [bitlen_eq, treeDepth]

theorem bitlen_le (y : Nat) (h : y < 2 ^ 64) : bitlen y ≤ 64 := by
  rw [bitlen_eq]
  split
  · omega
  · have := Nat.log2_lt (n := y) (k := 64) (by omega) |>.mpr h; omega

theorem shr1 {y : Nat} (h : y < 2 ^ 64) : BitVec.ofNat 64 y >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (y / 2) := by
  apply BitVec.eq_of_toNat_eq
  have : (1 : BitVec 6).toNat = 1 := rfl
  rw [this, BitVec.toNat_ushiftRight, toNat_of h, toNat_of (by omega), Nat.shiftRight_eq_div_pow]

theorem depth_loop (P : Pub) : ∀ (y j : Nat) (R : Regs), R 16 = some (BitVec.ofNat 64 y) →
    R 9 = some (BitVec.ofNat 64 j) → R 0 = some 0 → y < 2 ^ 64 → j + bitlen y < 2 ^ 64 →
    RunB P 0x1768 R 0x1774
      (Function.update (Function.update R 16 (some 0)) 9 (some (BitVec.ofNat 64 (j + bitlen y)))) (4 * bitlen y + 1) := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro j R h16 h9 h0 hy hj
    by_cases e : y = 0
    · subst e
      refine RunB.of (Run.weaken (brT (vx := BitVec.ofNat 64 0) (vy := 0) at_98 (by img) (by decide) h16 h0
        (by decide) (by decide)) ?_) (by rw [bitlen]; simp)
      intro x v hx
      by_cases a9 : x = 9
      · subst a9; simp at hx; rw [← hx, h9, bitlen]; try simp
      by_cases a16 : x = 16
      · subst a16; simp at hx; rw [← hx, h16]; try rfl
      rw [Function.update_of_ne a9, Function.update_of_ne a16] at hx; exact hx
    · have hb := bitlen_pos e
      have ihy := ih (y / 2) (by omega) (j + 1)
        (Function.update (Function.update R 16 (some (BitVec.ofNat 64 y >>> (1 : BitVec 6).toNat))) 9
          (some (BitVec.ofNat 64 j + 0x1)))
        (by rw [Function.update_of_ne (by decide), Function.update_self, shr1 hy])
        (by rw [Function.update_self, bv_succ])
        (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h0]) (by omega) (by omega)
      obtain ⟨A, n, hn, r⟩ := ihy
      refine RunB.of (Run.weaken ((((brF (vx := BitVec.ofNat 64 y) (vy := 0) at_98 (by img) (by decide) h16 h0
        (by rw [show (0 : Addr) = BitVec.ofNat 64 0 from rfl, eq_tk hy (by decide)]; simp [e])).trans
        (srliR at_9c (by img) (by decide) rfl (by decide) h16)).trans
        (addiR at_a0 (by img) (by decide) rfl (by decide) (by rw [Function.update_of_ne (by decide)]; exact h9))).trans
        (jumpR at_a2 (by img) (by decide) (by decide)) |>.trans r) ?_) (by rw [hb]; omega)
      intro x v hx
      by_cases a9 : x = 9
      · subst a9; simp only [Function.update_self, Option.some.injEq] at hx
        rw [← hx, Function.update_self, hb, show j + 1 + bitlen (y / 2) = j + (bitlen (y / 2) + 1) by omega]
      by_cases a16 : x = 16
      · subst a16; simp at hx; rw [← hx]; simp
      rw [Function.update_of_ne a9, Function.update_of_ne a16] at hx
      rw [Function.update_of_ne a9, Function.update_of_ne a16, Function.update_of_ne a9, Function.update_of_ne a16]
      exact hx

end Ssz.RISCV64.GG
