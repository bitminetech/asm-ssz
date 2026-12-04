import SszProofs.ARM64.ssz_verify_merkle_proof.Exec

/-!
Bit facts of the checks of `ssz_verify_merkle_proof`: CLZ gives the depth
`63 - clz = log2 g` for `g ≠ 0`; the flags of CMP give equality (Z) and the
unsigned order (C); LSRV and bit 0 give bit `k` of `g`.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64

theorem lt_pow_of_bit_false (n k : Nat) (hn : n < 2 ^ (k + 1)) (hb : n.testBit k = false) : n < 2 ^ k := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at hb
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hd : n / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hn; omega)
  have hb' := of_decide_eq_false hb
  have h0 : n / 2 ^ k = 0 := by
    generalize n / 2 ^ k = q at hd hb' ⊢
    omega
  rwa [Nat.div_eq_zero_iff_lt hp] at h0

theorem ge_pow_of_bit_true (n k : Nat) (hb : n.testBit k = true) : 2 ^ k ≤ n :=
  Nat.ge_two_pow_of_testBit hb

theorem clz_loop (v : BitVec 64) : ∀ k, k ≤ 64 → v.toNat < 2 ^ k → v.toNat ≠ 0 →
    countLeadingZeros.loop v k = 63 - Nat.log2 v.toNat
  | 0, _, hv, h0 => by simp at hv; omega
  | k + 1, hk, hv, h0 => by
    simp only [countLeadingZeros.loop]
    by_cases hb : v.getLsbD k = true
    · rw [if_pos hb]
      have hb' : v.toNat.testBit k = true := by rw [← BitVec.getLsbD]; exact hb
      have lo := ge_pow_of_bit_true _ _ hb'
      have e : Nat.log2 v.toNat = k := (Nat.log2_eq_iff h0).mpr ⟨lo, hv⟩
      omega
    · rw [if_neg hb]
      have hb' : v.toNat.testBit k = false := by
        rw [← BitVec.getLsbD]; simpa using hb
      exact clz_loop v k (by omega) (lt_pow_of_bit_false _ _ hv hb') h0

theorem clz_eq (v : BitVec 64) (h0 : v ≠ 0#64) : countLeadingZeros v = 63 - Nat.log2 v.toNat := by
  have h0' : v.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  exact clz_loop v 64 (Nat.le_refl _) v.isLt h0'

theorem log2_lt (v : BitVec 64) : Nat.log2 v.toNat < 64 := by
  by_cases h : v.toNat = 0
  · rw [h]; decide
  · exact (Nat.log2_lt h).mpr v.isLt

/-- The depth register: `63 - clz g`. -/
theorem depth_eq (v : BitVec 64) (h0 : v ≠ 0#64) :
    BitVec.ofNat 64 63 - BitVec.ofNat 64 (countLeadingZeros v) = BitVec.ofNat 64 (Nat.log2 v.toNat) := by
  rw [clz_eq v h0]
  have := log2_lt v
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp; omega

theorem flags_z (a b : BitVec 64) : (subFlags a b).z = decide (a = b) := by
  have e : (subFlags a b).z = ((AddWithCarry64 a (~~~b) true).1 == 0#64) := rfl
  rw [e, Crypto.ARM64.Imported.addWithCarry64_sub]
  by_cases h : a = b
  · subst h; simp
  · have : a - b ≠ 0#64 := fun h' => h (by bv_omega)
    simp [this, h]

theorem flags_c (a b : BitVec 64) : (subFlags a b).c = decide (b.toNat ≤ a.toNat) :=
  Crypto.ARM64.Imported.carry64_sub_ge a b

/-- Bit 0 of `g >>> k` is bit `k` of `g`. -/
theorem shift_bit (g : BitVec 64) (k : Nat) (hk : k < 64) :
    (g >>> ((BitVec.ofNat 64 k).toNat % 64)).getLsbD 0 = g.toNat.testBit k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk,
    BitVec.getLsbD_ushiftRight, Nat.add_zero, BitVec.getLsbD]

end Ssz.ARM64.ssz_verify_merkle_proof
