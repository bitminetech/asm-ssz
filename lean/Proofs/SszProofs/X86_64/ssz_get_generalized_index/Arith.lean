import SszProofs.X86_64.ssz_get_generalized_index.Steps
import SszProofs.X86_64.Bridge

/-! Register arithmetic of `ssz_get_generalized_index`: the values the loop
computes, as natural numbers, and the flag conditions its jumps read. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64

abbrev nv (n : Nat) : Val := BitVec.ofNat 64 n

theorem nv_toNat {n : Nat} (h : n < 2 ^ 64) : (nv n).toNat = n := toNat_ofNat_lt h

theorem nv_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : nv x = nv y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [nv_toNat hx, nv_toNat hy] at this
  · intro h; rw [h]

/-! ## Flags -/

theorem sub_cf (a b : Val) (f : Flags) : (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, and_mask_q]

theorem sub_zf (a b : Val) (f : Flags) : (Flags.sub .q a b f).zf = decide (a = b) := by
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, and_mask_q]
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; bv_omega
  · intro h; subst h; simp

theorem ae_sub (a b : Val) (f : Flags) : Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp only [Cc.eval, sub_cf]; by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem e_sub (a b : Val) (f : Flags) : Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, sub_zf]

theorem ne_sub (a b : Val) (f : Flags) : Cc.ne.eval (Flags.sub .q a b f) = !decide (a = b) := by
  simp only [Cc.eval, sub_zf]

theorem be_sub (a b : Val) (f : Flags) : Cc.be.eval (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  simp only [Cc.eval, sub_cf, sub_zf]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : a.toNat < b.toNat <;> simp [h, h2] <;> omega

theorem a_sub (a b : Val) (f : Flags) : Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval, sub_cf, sub_zf]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : a.toNat < b.toNat <;> simp [h, h2] <;> omega

theorem b_sub (a b : Val) (f : Flags) : Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp only [Cc.eval, sub_cf]

theorem logic_zf (v : Val) (af : Bool) (f : Flags) : (Flags.logic .q v af f).zf = decide (v = 0) := by
  simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, and_mask_q]
  rw [Bool.eq_iff_iff]; simp

theorem e_logic (v : Val) (af : Bool) (f : Flags) : Cc.e.eval (Flags.logic .q v af f) = decide (v = 0) := by
  simp only [Cc.eval, logic_zf]

theorem ne_logic (v : Val) (af : Bool) (f : Flags) : Cc.ne.eval (Flags.logic .q v af f) = !decide (v = 0) := by
  simp only [Cc.eval, logic_zf]

/-! ## Values -/

theorem imul_key (a b : Int) (x y : Nat) (ha : a % 18446744073709551616 = (x : Int) % 18446744073709551616)
    (hb : b % 18446744073709551616 = (y : Int) % 18446744073709551616) :
    ((a * b) % 340282366920938463463374607431768211456).toNat % 18446744073709551616 = x * y % 18446744073709551616 := by
  have nn : 0 ≤ (a * b) % 340282366920938463463374607431768211456 := Int.emod_nonneg _ (by decide)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg nn, Int.natCast_emod]
  push_cast
  rw [Int.emod_emod_of_dvd _ (⟨18446744073709551616, rfl⟩ :
      (18446744073709551616 : Int) ∣ 340282366920938463463374607431768211456),
    Int.mul_emod, ha, hb, ← Int.mul_emod]

theorem imul_eq (x y : Val) : (Value.imulPair .q x y).1 = x * y := by
  unfold Value.imulPair Value.sval Value.uval Value.msb
  simp only [Value.trunc, and_mask_q]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hx := x.isLt
  have hy := y.isLt
  simp only [show Size.q.bits = 64 from rfl, show (2 : Int) ^ (2 * 64) = 340282366920938463463374607431768211456 from rfl,
    Nat.mod_mod, show (2 ^ 64 : Nat) = 18446744073709551616 from rfl]
  apply imul_key <;> split <;> omega

theorem toNat_or_lt (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha hb

theorem shrd_nat (p : Nat) : (p % 2 ^ 64 % 2 ^ 64) >>> 5 ||| ((p / 2 ^ 64 % 2 ^ 64) <<< (64 - 5)) % 2 ^ 64
    = p / 32 % 2 ^ 64 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_mod, show (32 : Nat) = 2 ^ 5 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 64
  · by_cases h59 : i < 59
    · simp only [hi, decide_true, Bool.true_and, show i + 5 < 64 by omega, show ¬ (64 - 5 ≤ i) by omega,
        decide_false, Bool.false_and, Bool.or_false]
    · simp only [hi, decide_true, Bool.true_and, show ¬ (i + 5 < 64) by omega, show 64 - 5 ≤ i by omega,
        decide_false, Bool.false_and, Bool.false_or]
      rw [show i - (64 - 5) + 64 = i + 5 by omega]
      simp only [show i - (64 - 5) < 64 by omega, decide_true, Bool.true_and]
  · simp [hi, show ¬ (i + 5 < 64) by omega]

/-- `mul` then `shrd $5`: the low 64 bits of the product shifted right by 5. -/
theorem mul_shrd (a b : Val) :
    Flags.dshiftRes .shrd .q (Value.mulPair .q a b).1 (Value.mulPair .q a b).2 5 =
      nv (a.toNat * b.toNat / 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Flags.dshiftRes, Value.mulPair, Value.uval, Value.trunc, and_mask_q, BitVec.toNat_or,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show Size.q.bits = 64 from rfl,
    show (5 : Nat) = 5 from rfl]
  exact shrd_nat _

theorem shr63 (x : Nat) (hx : x < 2 ^ 64) :
    nv x >>> ((0x3f : BitVec 8).toNat % 64) = nv (if 2 ^ 63 ≤ x then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight]
  rw [show (0x3f : BitVec 8).toNat % 64 = 63 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.shiftRight_eq_div_pow]
  split <;> simp <;> omega

theorem lea_dbl (x : Nat) : nv x + nv x * 1 + 1 = nv (x * 2 % 2 ^ 64 + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : Val).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h1]
  omega

theorem shl1 (x : Nat) : nv x <<< ((1 : BitVec 8).toNat % 64) = nv (x * 2 % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show (1 : BitVec 8).toNat % 64 = 1 from rfl]
  rw [Nat.shiftLeft_eq]; omega

theorem clzN_eq (v : Val) : ∀ n, v.toNat < 2 ^ n → v.toNat ≠ 0 → Value.clzN v n = n - 1 - Nat.log2 v.toNat
  | 0, h, nz => by simp at h; omega
  | n + 1, h, nz => by
    simp only [Value.clzN]
    by_cases hb : 2 ^ n ≤ v.toNat
    · have bit : v.getLsbD n = true := by
        have h1 : 1 ≤ v.toNat / 2 ^ n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega)
        have h2 : v.toNat / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr (by rw [Nat.pow_succ] at h; omega)
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, show v.toNat / 2 ^ n = 1 by omega]
        rfl
      have : Nat.log2 v.toNat = n := by
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.log2_lt nz).mpr h)
        · exact (Nat.le_log2 nz).mpr hb
      simp [bit, this]
    · have bit : v.getLsbD n = false := by
        rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by omega)
      have ih := clzN_eq v n (by omega) nz
      have hl : Nat.log2 v.toNat < n := (Nat.log2_lt nz).mpr (by omega)
      simp only [bit, Bool.false_eq_true, if_false, ih]
      omega

theorem bsr_index (v : Val) (nz : v ≠ 0) : Value.bitScanReverse .q v = Nat.log2 v.toNat := by
  have nz' : v.toNat ≠ 0 := by intro h; exact nz (BitVec.eq_of_toNat_eq (by simpa using h))
  have tr : Value.trunc .q v = v := and_mask_q v
  have hl : Nat.log2 v.toNat < 64 := (Nat.log2_lt nz').mpr v.isLt
  simp only [Value.bitScanReverse, Value.clz, tr]
  rw [show Size.q.bits = 64 from rfl]
  rw [clzN_eq v 64 v.isLt nz']
  show 64 - 1 - (64 - 1 - Nat.log2 v.toNat) = _
  omega

end Ssz.X86_64.ssz_get_generalized_index
