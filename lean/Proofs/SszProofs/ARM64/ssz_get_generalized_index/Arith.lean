import SszProofs.ARM64.ssz_get_generalized_index.Step

/-!
Flags and bit operations of the instruction forms of `ssz_get_generalized_index`,
as natural-number facts.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64

set_option maxRecDepth 100000

theorem sub_usum (x y : BitVec 64) :
    (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
  omega

theorem awc_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, ite_true]
  rw [BitVec.msb_eq_decide, sub_usum]
  have hx := x.isLt; have hy := y.isLt
  apply decide_eq_decide.mpr; omega

theorem awc_sub_fst (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, ite_true]
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, sub_usum, BitVec.toNat_sub]
  have hx := x.isLt; have hy := y.isLt
  omega

theorem awc_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have z : ∀ a b c, (AddWithCarry64 a b c).2.z = ((AddWithCarry64 a b c).1 == 0#64) := fun _ _ _ => rfl
  rw [z, awc_sub_fst]
  by_cases e : x = y
  · subst e; simp
  · have : x - y ≠ 0#64 := fun h => e (by have := congrArg (· + y) h; simp only [BitVec.sub_add_cancel, BitVec.zero_add] at this; exact this)
    simp [e, this]

theorem add_usum (x : BitVec 64) :
    (0#65 + ((1#64).zeroExtend 65 + x.zeroExtend 65)).toNat = x.toNat + 1 := by
  have hx := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem awc_add1_z (x : BitVec 64) :
    (AddWithCarry64 x 1#64 false).2.z = decide (x.toNat = 2 ^ 64 - 1) := by
  simp only [AddWithCarry64, Bool.false_eq_true, ite_false]
  apply decide_eq_decide.mpr
  rw [← BitVec.toNat_inj, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, add_usum]
  have hx := x.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem add2_usum (x : BitVec 64) :
    (0#65 + ((2#64).zeroExtend 65 + x.zeroExtend 65)).toNat = x.toNat + 2 := by
  have hx := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem awc_add2_z (x : BitVec 64) :
    (AddWithCarry64 x 2#64 false).2.z = decide (x.toNat = 2 ^ 64 - 2) := by
  simp only [AddWithCarry64, Bool.false_eq_true, ite_false]
  apply decide_eq_decide.mpr
  rw [← BitVec.toNat_inj, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, add2_usum]
  have hx := x.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem cond_cs (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat ≤ x.toNat) := by
  rw [← awc_sub_c]; rfl

theorem cond_cc (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  show (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [awc_sub_c]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h] <;> omega
  · simp [h] <;> omega

theorem cond_eq (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  rw [← awc_sub_z]; rfl

theorem cond_ne (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  rw [← awc_sub_z]; rfl

theorem cond_hi (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  show ((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z) = _
  rw [awc_sub_c, awc_sub_z]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : y.toNat ≤ x.toNat
    · simp [h, h2] <;> omega
    · simp [h, h2] <;> omega

theorem cond_ls (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  show (!ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2) = _
  rw [cond_hi]
  by_cases h : y.toNat < x.toNat
  · simp [h] <;> omega
  · simp [h] <;> omega

theorem cond_ne_add1 (x : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x 1#64 false).2 = !decide (x.toNat = 2 ^ 64 - 1) := by
  rw [← awc_add1_z]; rfl

theorem cond_eq_add1 (x : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x 1#64 false).2 = decide (x.toNat = 2 ^ 64 - 1) := by
  rw [← awc_add1_z]; rfl

theorem cond_ne_add2 (x : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x 2#64 false).2 = !decide (x.toNat = 2 ^ 64 - 2) := by
  rw [← awc_add2_z]; rfl

theorem imm_ext (k : Nat) (h : k < 4096) : ((BitVec.ofNat 12 k).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem imm16_ext (k : Nat) (h : k < 65536) : ((BitVec.ofNat 16 k).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem shift64_lsl0 (v : BitVec 64) : shift64 v .LSL 0 = v := by simp [shift64]

theorem ubfm_lsl1 (d v : BitVec 64) : evalBitfield .W64 .UBFM d v 63 62 = v <<< 1 := rfl
theorem ubfm_lsr1 (d v : BitVec 64) : evalBitfield .W64 .UBFM d v 1 63 = v >>> 1 := rfl
theorem ubfm_lsr5 (d v : BitVec 64) : evalBitfield .W64 .UBFM d v 5 63 = v >>> 5 := rfl
theorem ubfm_lsr8 (d v : BitVec 64) : evalBitfield .W64 .UBFM d v 8 63 = v >>> 8 := rfl

end Ssz.ARM64.ssz_get_generalized_index
