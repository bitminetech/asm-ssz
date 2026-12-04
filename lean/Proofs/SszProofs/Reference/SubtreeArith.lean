import Mathlib.Tactic.Ring

/-!
Arithmetic of the frontier loop of `ssz_subtree_root`: the bits of the leaf number `k`
as `k / 2^j % 2`, and the first leaf `k / 2^j × 2^j` of the block of 2^j leaves that
holds leaf `k`.
-/
namespace Ssz.Proofs.Reference.SubtreeArith

theorem pow_pos' (j : Nat) : 0 < 2 ^ j := Nat.two_pow_pos j

theorem bit_eq (k j : Nat) : k.testBit j = decide (k / 2 ^ j % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq

theorem div_succ (k j : Nat) : k / 2 ^ (j + 1) = k / 2 ^ j / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem blk_one (k j : Nat) (h : k / 2 ^ j % 2 = 1) :
    k / 2 ^ (j + 1) * 2 ^ (j + 1) + 2 ^ j = k / 2 ^ j * 2 ^ j := by
  rw [div_succ, Nat.pow_succ]
  generalize k / 2 ^ j = r at *
  generalize 2 ^ j = P
  obtain ⟨q, rfl⟩ : ∃ q, r = 2 * q + 1 := ⟨r / 2, by omega⟩
  rw [show (2 * q + 1) / 2 = q by omega]
  ring

theorem blk_zero (k j : Nat) (h : k / 2 ^ j % 2 = 0) :
    k / 2 ^ (j + 1) * 2 ^ (j + 1) = k / 2 ^ j * 2 ^ j := by
  rw [div_succ, Nat.pow_succ]
  generalize k / 2 ^ j = r at *
  generalize 2 ^ j = P
  obtain ⟨q, rfl⟩ : ∃ q, r = 2 * q := ⟨r / 2, by omega⟩
  rw [show 2 * q / 2 = q by omega]
  ring

theorem blk_le (k j : Nat) : k / 2 ^ j * 2 ^ j ≤ k := Nat.div_mul_le_self k _

theorem lt_blk (k j : Nat) : k < k / 2 ^ j * 2 ^ j + 2 ^ j := by
  have h1 := Nat.div_add_mod k (2 ^ j)
  have h2 := Nat.mod_lt k (pow_pos' j)
  rw [Nat.mul_comm] at h1
  omega

theorem mod_succ (k j : Nat) : k % 2 ^ (j + 1) = k % 2 ^ j + 2 ^ j * (k / 2 ^ j % 2) :=
  Nat.mod_pow_succ

theorem low_step (k j : Nat) (h1 : k % 2 ^ j = 2 ^ j - 1) (hb : k / 2 ^ j % 2 = 1) :
    k % 2 ^ (j + 1) = 2 ^ (j + 1) - 1 := by
  rw [mod_succ, h1, hb, Nat.pow_succ]
  have := pow_pos' j
  omega

/-- After the merge stops at `j`: the low `j` bits of `k` are 1 and bit `j` is 0. -/
theorem succ_div (k j : Nat) (h1 : k % 2 ^ j = 2 ^ j - 1) : (k + 1) / 2 ^ j = k / 2 ^ j + 1 := by
  have h := Nat.div_add_mod k (2 ^ j)
  have hp := pow_pos' j
  have : k + 1 = 2 ^ j * (k / 2 ^ j + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.mul_div_cancel_left _ hp]

theorem succ_bit (k j : Nat) (h1 : k % 2 ^ j = 2 ^ j - 1) (hz : k / 2 ^ j % 2 = 0) :
    (k + 1) / 2 ^ j % 2 = 1 := by
  rw [succ_div k j h1]; omega

theorem succ_blk (k j : Nat) (h1 : k % 2 ^ j = 2 ^ j - 1) (hz : k / 2 ^ j % 2 = 0) :
    (k + 1) / 2 ^ (j + 1) * 2 ^ (j + 1) = k / 2 ^ j * 2 ^ j := by
  rw [← blk_zero k j hz, div_succ, div_succ, succ_div k j h1]
  congr 1
  omega

theorem succ_high (k j i : Nat) (h1 : k % 2 ^ j = 2 ^ j - 1) (hz : k / 2 ^ j % 2 = 0) (hi : j < i) :
    (k + 1) / 2 ^ i = k / 2 ^ i := by
  obtain ⟨t, rfl⟩ : ∃ t, i = j + 1 + t := ⟨i - j - 1, by omega⟩
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, div_succ, div_succ, succ_div k j h1]
  congr 1
  omega

theorem succ_low (k j i : Nat) (h1 : k % 2 ^ j = 2 ^ j - 1) (hi : i < j) :
    (k + 1) / 2 ^ i % 2 = 0 := by
  have h := Nat.div_add_mod k (2 ^ j)
  have hp := pow_pos' j
  have hk : k + 1 = 2 ^ j * (k / 2 ^ j + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  obtain ⟨t, rfl⟩ : ∃ t, j = i + 1 + t := ⟨j - i - 1, by omega⟩
  rw [hk, Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_div_cancel_left _ (pow_pos' i)]
  rw [Nat.pow_one, Nat.mul_assoc, Nat.mul_mod_right]

/-- A power of two is even above `j` bits. -/
theorem pow_div_even (d j : Nat) (hj : j < d) : 2 ^ d / 2 ^ j % 2 = 0 := by
  rw [Nat.pow_div (by omega) (by decide)]
  obtain ⟨t, ht⟩ : ∃ t, d - j = t + 1 := ⟨d - j - 1, by omega⟩
  rw [ht, Nat.pow_succ, Nat.mul_mod_left]

theorem pow_mod_zero (d j : Nat) (hj : j ≤ d) : 2 ^ d % 2 ^ j = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hj)

end Ssz.Proofs.Reference.SubtreeArith
