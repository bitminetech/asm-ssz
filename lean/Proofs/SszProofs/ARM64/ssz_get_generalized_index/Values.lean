import SszProofs.ARM64.ssz_get_generalized_index.Splice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The 64-bit values of the model as natural numbers: address sums, shifts, the
tree depth from `clz`, and the packed chunk from `mul`, `umulh`, `lsr`, `orr`.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64

set_option maxRecDepth 100000

theorem bv_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv_lin (a b c : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b * BitVec.ofNat 64 c = BitVec.ofNat 64 (a + b * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp [Nat.add_mod, Nat.mul_mod]

theorem bv_shl (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp [Nat.mul_mod]

theorem bv_shr (a k : Nat) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem bv_eq_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · rintro rfl; rfl

theorem bv_toNat (a : Nat) (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

/-! ## Tree depth -/

theorem clz_loop (v : BitVec 64) : ∀ k, k ≤ 64 → v.toNat < 2 ^ k →
    countLeadingZeros.loop v k = if v.toNat = 0 then 64 else 63 - Nat.log2 v.toNat
  | 0, _, h => by
    have : v.toNat = 0 := by simpa using h
    simp [countLeadingZeros.loop, this]
  | k + 1, hk, h => by
    simp only [countLeadingZeros.loop]
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    by_cases big : 2 ^ k ≤ v.toNat
    · have q : v.toNat / 2 ^ k = 1 := by
        apply Nat.div_eq_of_lt_le
        · simpa using big
        · rw [Nat.pow_succ] at h; omega
      have hv : v.toNat ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
      have hl : Nat.log2 v.toNat = k := by
        rw [Nat.log2_eq_iff hv]; exact ⟨big, h⟩
      simp [q, hv, hl]
    · have q : v.toNat / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      simp only [q, Nat.zero_mod, decide_eq_true_eq]
      simp only [show ¬((0 : Nat) = 1) by decide, if_false]
      exact clz_loop v k (by omega) (by omega)

theorem clz_eq (v : BitVec 64) : countLeadingZeros v = if v.toNat = 0 then 64 else 63 - Nat.log2 v.toNat :=
  clz_loop v 64 le_rfl v.isLt

theorem log2_lt (v : Nat) (hv : v < 2 ^ 64) : Nat.log2 v < 64 := by
  by_cases z : v = 0
  · subst z; simp
  · exact (Nat.log2_lt z).mpr hv

theorem dep_eq (c : Nat) (hc : c < 2 ^ 64) :
    dep (BitVec.ofNat 64 c) = BitVec.ofNat 64 (Ssz.Reference.treeDepth c) := by
  unfold dep Ssz.Reference.treeDepth
  rw [bv_toNat c hc]
  by_cases c0 : c < 1
  · have : c - 1 = 0 := by omega
    rw [if_pos c0, if_pos this, clz_eq]; rfl
  rw [if_neg c0, clz_eq]
  have hsub : (BitVec.ofNat 64 c - 1#64).toNat = c - 1 := by
    rw [BitVec.toNat_sub, bv_toNat c hc]; simp; omega
  rw [hsub]
  by_cases c1 : c - 1 = 0
  · rw [if_pos c1, if_pos c1]; rfl
  · rw [if_neg c1, if_neg c1]
    have := log2_lt (c - 1) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_toNat _ (by omega), bv_toNat _ (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## Packed chunk -/

theorem packed_eq (s z : Nat) (hs : s < 2 ^ 64) (hz : z < 2 ^ 64) :
    packed (BitVec.ofNat 64 s) (BitVec.ofNat 64 z) = BitVec.ofNat 64 (s * z / 32 % 2 ^ 64) := by
  unfold packed
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, lsl_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have hP : s * z < 2 ^ 128 := by
    calc s * z < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hs hz
      _ = 2 ^ 128 := by norm_num
  have hhi : ((((BitVec.ofNat 64 s).zeroExtend 128 * (BitVec.ofNat 64 z).zeroExtend 128) >>> 64).truncate 64).toNat =
      s * z / 2 ^ 64 := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hz, Nat.shiftRight_eq_div_pow]
    have hs' : s < 2 ^ 128 := by omega
    have hz' : z < 2 ^ 128 := by omega
    rw [Nat.mod_eq_of_lt hs', Nat.mod_eq_of_lt hz', Nat.mod_eq_of_lt hP,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))]
  rw [hhi, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hz, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reduceMod]
  generalize hP' : s * z = P at hP ⊢
  rw [Nat.shiftLeft_eq]
  -- P = hi * 2^64 + lo
  have split := Nat.div_add_mod P (2 ^ 64)
  generalize hhi' : P / 2 ^ 64 = hi at split
  generalize hlo : P % 2 ^ 64 = lo at split
  have hlo' : lo < 2 ^ 64 := by rw [← hlo]; exact Nat.mod_lt _ (by positivity)
  have hhiq : hi * 2 ^ 59 % 2 ^ 64 = hi % 32 * 2 ^ 59 := by
    rw [show (2 : Nat) ^ 64 = 32 * 2 ^ 59 by norm_num, Nat.mul_mod_mul_right]
  rw [hhiq]
  have lt59 : lo / 2 ^ 5 < 2 ^ 59 := by
    apply Nat.div_lt_of_lt_mul; norm_num; omega
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt lt59, Nat.shiftLeft_eq]
  rw [← split]
  have : (2 ^ 64 * hi + lo) / 32 = hi * 2 ^ 59 + lo / 32 := by
    rw [show 2 ^ 64 * hi = 32 * (hi * 2 ^ 59) by ring, Nat.mul_add_div (by norm_num)]
  rw [this]
  have hm : (hi * 2 ^ 59 + lo / 32) % 2 ^ 64 = hi % 32 * 2 ^ 59 + lo / 32 := by
    rw [Nat.add_mod, hhiq, Nat.mod_eq_of_lt (show lo / 32 < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt]
    have : hi % 32 < 32 := Nat.mod_lt _ (by norm_num)
    norm_num at lt59 ⊢; omega
  have l64 : hi % 32 * 2 ^ 59 + lo / 32 < 2 ^ 64 := by
    have : hi % 32 < 32 := Nat.mod_lt _ (by norm_num)
    norm_num at lt59 ⊢; omega
  rw [hm, bv_toNat _ l64]; rfl

end Ssz.ARM64.ssz_get_generalized_index
