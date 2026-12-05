import SszProofs.ARM64.Machine

/-!
Byte-level memory facts for 64-bit loads and stores in the imported model.
Address ranges use the wrapping distance `(p - base).toNat`, so a range is the
set of addresses at most `bytes - 1` above its base, modulo 2^64.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

/-- `p` lies in the `bytes` bytes from `base`, modulo 2^64. -/
def Within (base : BitVec 64) (bytes : Nat) (p : BitVec 64) : Prop := (p - base).toNat < bytes

/-- Two ranges share no byte. -/
def Apart (a : BitVec 64) (m : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ p, ¬(Within a m p ∧ Within b n p)

/-- Two 8-byte ranges do not overlap. -/
def Sep8 (a b : BitVec 64) : Prop := 8 ≤ (b - a).toNat ∧ 8 ≤ (a - b).toNat

theorem toNat_add_small (a : BitVec 64) (c : Nat) (h : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : c < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem within_offset (a : BitVec 64) (c bytes : Nat) (h : c < bytes) (small : c < 2 ^ 64) :
    Within a bytes (a + BitVec.ofNat 64 c) := by
  unfold Within
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact h

theorem ne_of_not_within {a p : BitVec 64} {n k : Nat} (out : ¬Within a n p) (hk : k < n) :
    p ≠ a + BitVec.ofNat 64 k := by
  intro h
  apply out
  unfold Within
  rw [h, address_delta, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hk

theorem read8_write64_out (m : Memory) (a p v : BitVec 64) (out : ¬Within a 8 p) :
    (m.write64 a v).read8 p = m.read8 p := by
  have n := fun k (hk : k < 8) => ne_of_not_within out hk
  simp only [Memory.write64, read8_write8]
  rw [if_neg (n 7 (by omega)), if_neg (n 6 (by omega)), if_neg (n 5 (by omega)), if_neg (n 4 (by omega)),
    if_neg (n 3 (by omega)), if_neg (n 2 (by omega)), if_neg (n 1 (by omega)), if_neg (n 0 (by omega))]

theorem perm_write64 (m : Memory) (a p v : BitVec 64) : (m.write64 a v).perm p = m.perm p := by
  simp only [Memory.write64, perm_write8]

theorem canRead_write64 (m : Memory) (a v p : BitVec 64) (n : Nat) (h : m.canRead p n = true) :
    (m.write64 a v).canRead p n = true := by
  simp only [Memory.write64]
  repeat apply canRead_write8
  exact h

theorem canWrite_write64 (m : Memory) (a v p : BitVec 64) (n : Nat) :
    (m.write64 a v).canWrite p n = m.canWrite p n := by
  have := canWrite_writeSized m .X64 a v p n
  simpa only [Memory.writeSized] using this

private theorem offsets_ne (a : BitVec 64) (i j : Nat) (hi : i < 8) (hj : j < 8) (ne : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro h
  have := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp h)
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact ne this

theorem join_double_bytes (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  all_goals simp (config := { decide := true })

theorem read8_write64_at (m : Memory) (a v : BitVec 64) (k : Nat) (hk : k < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  simp only [Memory.write64, read8_write8, BitVec.add_right_inj]
  interval_cases k <;> simp (config := { decide := true })

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  simp only [Memory.read64]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, read8_write64_at m a v 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, read8_write64_at m a v 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, read8_write64_at m a v 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, read8_write64_at m a v 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, read8_write64_at m a v 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, read8_write64_at m a v 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, read8_write64_at m a v 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, read8_write64_at m a v 7 (by omega)]
  exact join_double_bytes v

theorem read64_congr {m m' : Memory} {p : BitVec 64}
    (h : ∀ k, k < 8 → m'.read8 (p + BitVec.ofNat 64 k) = m.read8 (p + BitVec.ofNat 64 k)) :
    m'.read64 p = m.read64 p := by
  simp only [Memory.read64]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, h 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, h 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, h 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, h 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, h 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, h 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, h 7 (by omega)]

theorem read64_write64_sep (m : Memory) (a b v : BitVec 64) (sep : Sep8 a b) :
    (m.write64 a v).read64 b = m.read64 b := by
  apply read64_congr
  intro k hk
  apply read8_write64_out
  unfold Within
  have d : b + BitVec.ofNat 64 k - a = (b - a) + BitVec.ofNat 64 k := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k),
      ← BitVec.add_assoc]
  rw [d]
  have s1 := sep.1
  have s2 := sep.2
  have total : (b - a).toNat + (a - b).toNat = 2 ^ 64 := by
    have : a - b = -(b - a) := by
      rw [BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [this, BitVec.toNat_neg]
    have pos : 0 < (b - a).toNat := by omega
    have lt := (b - a).isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [toNat_add_small _ _ (by omega)]
  omega

/-- Ranges of the same base at constant offsets. -/
theorem sep8_offsets (a : BitVec 64) (c d : Nat) (h : c + 8 ≤ d ∨ d + 8 ≤ c) (hc : c < 2 ^ 63) (hd : d < 2 ^ 63) :
    Sep8 (a + BitVec.ofNat 64 c) (a + BitVec.ofNat 64 d) := by
  unfold Sep8
  rw [bv_add_sub_add_left, bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
  constructor <;> rcases h with h | h
  all_goals
    first
    | (rw [show 2 ^ 64 - c + d = 2 ^ 64 + (d - c) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [show 2 ^ 64 - d + c = 2 ^ 64 + (c - d) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [Nat.mod_eq_of_lt (by omega)]; omega)

/-- Offsets inside two byte-disjoint ranges give separated 8-byte ranges. -/
theorem sep8_apart (a b : BitVec 64) (m n c d : Nat) (apart : Apart a m b n)
    (hc : c + 8 ≤ m) (hd : d + 8 ≤ n) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) :
    Sep8 (a + BitVec.ofNat 64 c) (b + BitVec.ofNat 64 d) := by
  constructor
  · apply Nat.le_of_not_lt
    intro close
    apply apart (b + BitVec.ofNat 64 d)
    refine ⟨?_, within_offset b d n (by omega) (by omega)⟩
    unfold Within
    have e : b + BitVec.ofNat 64 d - a = (a + BitVec.ofNat 64 c - a) +
        (b + BitVec.ofNat 64 d - (a + BitVec.ofNat 64 c)) := by
      conv => lhs; rw [← BitVec.sub_add_cancel (b + BitVec.ofNat 64 d) (a + BitVec.ofNat 64 c)]
      rw [address_delta, BitVec.add_comm _ (a + BitVec.ofNat 64 c), BitVec.add_assoc, address_delta,
        BitVec.add_comm]
    rw [e, address_delta, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · apply Nat.le_of_not_lt
    intro close
    apply apart (a + BitVec.ofNat 64 c)
    refine ⟨within_offset a c m (by omega) (by omega), ?_⟩
    unfold Within
    have e : a + BitVec.ofNat 64 c - b = (b + BitVec.ofNat 64 d - b) +
        (a + BitVec.ofNat 64 c - (b + BitVec.ofNat 64 d)) := by
      conv => lhs; rw [← BitVec.sub_add_cancel (a + BitVec.ofNat 64 c) (b + BitVec.ofNat 64 d)]
      rw [address_delta, BitVec.add_comm _ (b + BitVec.ofNat 64 d), BitVec.add_assoc, address_delta,
        BitVec.add_comm]
    rw [e, address_delta, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

end Ssz.ARM64
