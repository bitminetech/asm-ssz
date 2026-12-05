import SszProofs.ARM64.Contract
import SszProofs.ARM64.Memory
import Mathlib.Tactic.Ring

/-!
Contract layouts (natural-number addresses over the baseline memory) read
through the imported Arm64 memory (64-bit wrapping addresses), and the
translation of contract ranges to the wrapping ranges of the machine proofs.
-/

namespace Ssz.ARM64.Bridge

open Arm64 Ssz.Layout

theorem append_value {n k : Nat} (high : BitVec n) (low : BitVec k) :
    (high ++ low).toNat = 2 ^ k * high.toNat + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt,
    Nat.shiftLeft_eq, Nat.mul_comm high.toNat]

/-- A contract u64 field is the 64-bit load at the same address. -/
theorem u64At_read64 (m : Crypto.Baseline.Memory) (mem : Arm64.Memory) (h : ∀ p, mem.read8 p = m p)
    (a : Nat) : u64At m a = (mem.read64 (BitVec.ofNat 64 a)).toNat := by
  have b (i : Nat) : mem.read8 (BitVec.ofNat 64 a + BitVec.ofNat 64 i) = m (addr (a + i)) := by
    rw [h, addr, BitVec.ofNat_add]
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
  have b4 := b 4; have b5 := b 5; have b6 := b 6; have b7 := b 7
  simp only [BitVec.ofNat_eq_ofNat, Nat.add_zero, BitVec.add_zero] at b0 b1 b2 b3 b4 b5 b6 b7
  unfold u64At readLE byteAt Arm64.Memory.read64
  simp only [append_value, BitVec.ofNat_eq_ofNat, BitVec.add_zero, b0, b1, b2, b3, b4, b5, b6, b7,
    UInt8.toNat, Nat.add_assoc]
  simp only [readLE, byteAt, UInt8.toNat, addr, Nat.add_zero, Nat.add_assoc]
  generalize (m (BitVec.ofNat 64 a)).toNat = x0
  generalize (m (BitVec.ofNat 64 (a + 1))).toNat = x1
  generalize (m (BitVec.ofNat 64 (a + 2))).toNat = x2
  generalize (m (BitVec.ofNat 64 (a + 3))).toNat = x3
  generalize (m (BitVec.ofNat 64 (a + 4))).toNat = x4
  generalize (m (BitVec.ofNat 64 (a + 5))).toNat = x5
  generalize (m (BitVec.ofNat 64 (a + 6))).toNat = x6
  generalize (m (BitVec.ofNat 64 (a + 7))).toNat = x7
  ring

/-- The 64-bit load of a contract u64 field. -/
theorem read64_u64At (m : Crypto.Baseline.Memory) (mem : Arm64.Memory) (h : ∀ p, mem.read8 p = m p)
    (a : Nat) : mem.read64 (BitVec.ofNat 64 a) = BitVec.ofNat 64 (u64At m a) := by
  rw [u64At_read64 m mem h a]
  simp

theorem toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem toNat_offset {a k : Nat} (h : a + k < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a + k := by
  rw [← BitVec.ofNat_add]; exact toNat_ofNat_lt h

/-- A wrapping range of the machine proofs is the contract range when it does not wrap. -/
theorem within_nat_iff {a n : Nat} (fits : a + n ≤ 2 ^ 64) (p : BitVec 64) :
    Ssz.ARM64.Within (BitVec.ofNat 64 a) n p ↔ Ssz.Layout.Within a n p := by
  unfold Ssz.ARM64.Within Ssz.Layout.Within
  by_cases hn : n = 0
  · subst hn; simp
  have ha : a < 2 ^ 64 := by omega
  have hp := p.isLt
  rw [BitVec.toNat_sub, toNat_ofNat_lt ha]
  constructor
  · intro w
    by_cases le : a ≤ p.toNat
    · rw [show 2 ^ 64 - a + p.toNat = 2 ^ 64 + (p.toNat - a) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at w
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at w
      omega
  · intro ⟨h1, h2⟩
    rw [show 2 ^ 64 - a + p.toNat = 2 ^ 64 + (p.toNat - a) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- Contract-apart ranges are apart as wrapping ranges. -/
theorem apart_of {a n b k : Nat} (fa : a + n ≤ 2 ^ 64) (fb : b + k ≤ 2 ^ 64) (h : Ssz.Layout.Apart a n b k) :
    Ssz.ARM64.Apart (BitVec.ofNat 64 a) n (BitVec.ofNat 64 b) k := by
  intro p ⟨h1, h2⟩
  rw [within_nat_iff fa] at h1
  rw [within_nat_iff fb] at h2
  unfold Ssz.Layout.Within at h1 h2
  unfold Ssz.Layout.Apart at h
  omega

/-- Bytes of an offset inside a contract range. -/
theorem within_offset_nat {a n k : Nat} (fits : a + n ≤ 2 ^ 64) (hk : k < n) :
    Ssz.Layout.Within a n (BitVec.ofNat 64 a + BitVec.ofNat 64 k) := by
  unfold Ssz.Layout.Within
  rw [toNat_offset (by omega)]
  omega

end Ssz.ARM64.Bridge
