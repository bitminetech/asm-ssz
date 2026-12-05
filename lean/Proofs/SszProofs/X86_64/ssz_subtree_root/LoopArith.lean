import SszProofs.X86_64.ssz_subtree_root.Loop1

/-! Arithmetic of the loop tests of `ssz_subtree_root`: the bit test `shr` + `test $1, %al`,
and the bound on the merge counter (`all_bits`). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64
open Ssz.X86_64.ssz_level_root (nv)

/-- Bits `0 … n−1` of `k` all set: `2^n ≤ k + 1`. -/
theorem all_bits : ∀ (n k : Nat), (∀ i < n, k.testBit i = true) → 2 ^ n ≤ k + 1
  | 0, _, _ => by simp
  | n + 1, k, h => by
    have h0 := h 0 (by omega)
    have hr : ∀ i < n, (k / 2).testBit i = true := fun i hi => by
      rw [← Nat.testBit_add_one]; exact h (i + 1) (by omega)
    have ih := all_bits n (k / 2) hr
    rw [Nat.testBit_eq_decide_div_mod_eq] at h0
    simp only [Nat.pow_zero, Nat.div_one, decide_eq_true_eq] at h0
    rw [Nat.pow_succ]
    omega

/-- A set bit `j` of `k < 2^d`: `j < d`. -/
theorem bit_lt {k j d : Nat} (hk : k < 2 ^ d) (hb : k.testBit j = true) : j < d := by
  have := Nat.ge_two_pow_of_testBit hb
  by_contra c
  have : 2 ^ d ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The bit test of `k >>> (j mod 64)` for `j < 64`. -/
theorem shr_bit (k j : Nat) (hk : k < 2 ^ 64) (hj : j < 64) :
    decide ((nv k >>> ((nv j).toNat % 64)).toNat % 2 = 0) = !(k.testBit j) := by
  have e1 : (nv j).toNat = j := toNat_ofNat_lt (by omega)
  rw [e1, Nat.mod_eq_of_lt hj, BitVec.toNat_ushiftRight, toNat_ofNat_lt hk, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  cases h : decide (k / 2 ^ j % 2 = 1)
  · have := of_decide_eq_false h; simp; omega
  · have := of_decide_eq_true h; simp; omega

/-- The 32-bit counter of the closing loop for `j < 64`. -/
theorem shr_bit_d (k j : Nat) (hk : k < 2 ^ 64) (hj : j < 64) :
    decide ((nv k >>> ((nv j &&& Size.d.mask &&& Size.d.mask).toNat % 64)).toNat % 2 = 0) = !(k.testBit j) := by
  have e : nv j &&& Size.d.mask &&& Size.d.mask = nv j := by
    apply BitVec.eq_of_toNat_eq
    have m : (Size.d.mask : Val) = BitVec.ofNat 64 0xffffffff := rfl
    rw [m, BitVec.toNat_and, BitVec.toNat_and, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    rw [Nat.and_assoc, Nat.and_self]
    rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rw [e]; exact shr_bit k j hk hj

end Ssz.X86_64.ssz_subtree_root
