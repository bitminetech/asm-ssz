import SszProofs.Reference.MerkleBase

/-!
Packed bits: EthLib's `packBits` of the bits that `unpackBits` reads from bytes
whose padding bits are clear gives the bytes back.
-/
namespace Ssz.Proofs.Reference.MerkleBits

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-- Bit `o` of `x`, kept when `o < r`, at its place. -/
def keep (x : UInt8) (r o : Nat) : UInt8 :=
  if (decide (o < r) && ((x >>> UInt8.ofNat o) &&& 1 == 1)) then (1 : UInt8) <<< UInt8.ofNat o else 0

def keepAll (x : UInt8) (r : Nat) : UInt8 :=
  keep x r 0 ||| keep x r 1 ||| keep x r 2 ||| keep x r 3 ||| keep x r 4 ||| keep x r 5 |||
    keep x r 6 ||| keep x r 7

theorem keepAll_table : ∀ n, n < 256 → ∀ r, r < 9 →
    (r = 8 ∨ (UInt8.ofNat n >>> UInt8.ofNat r == 0) = true) → keepAll (UInt8.ofNat n) r = UInt8.ofNat n := by
  decide +kernel

theorem keepAll_min (x : UInt8) (r : Nat) : keepAll x r = keepAll x (min r 8) := by
  simp only [keepAll, keep, Nat.lt_min]
  simp

theorem keepAll_self (x : UInt8) (r : Nat) (h : 8 ≤ r ∨ (x >>> UInt8.ofNat r == 0) = true) :
    keepAll x r = x := by
  rw [keepAll_min]
  have hx : UInt8.ofNat x.toNat = x := UInt8.ofNat_toNat
  have := keepAll_table x.toNat x.toNat_lt (min r 8) (by omega) (by
    rcases h with h | h
    · left; omega
    · by_cases hr : 8 ≤ r
      · left; omega
      · right; rw [hx, show min r 8 = r by omega]; exact h)
  rwa [hx] at this

theorem unpack_get (data : ByteArray) (n j o : Nat) (ho : o < 8) :
    (unpackBits data n)[j * 8 + o]?.getD false =
      (decide (o < n - j * 8) && ((data[j]?.getD 0 >>> UInt8.ofNat o) &&& 1 == 1)) := by
  unfold unpackBits
  have hdiv : (j * 8 + o) / 8 = j := by omega
  have hmod : (j * 8 + o) % 8 = o := by omega
  by_cases h : j * 8 + o < n
  · simp [Array.getElem?_map, h, hdiv, hmod, show o < n - j * 8 by omega]
  · simp [Array.getElem?_map, h, show ¬o < n - j * 8 by omega]

theorem packByte_unpack (data : ByteArray) (n j : Nat) :
    packByte (unpackBits data n) j = keepAll (data[j]?.getD 0) (n - j * 8) := by
  simp only [packByte, keepAll, keep]
  rw [unpack_get data n j 0 (by omega), unpack_get data n j 1 (by omega), unpack_get data n j 2 (by omega),
    unpack_get data n j 3 (by omega), unpack_get data n j 4 (by omega), unpack_get data n j 5 (by omega),
    unpack_get data n j 6 (by omega), unpack_get data n j 7 (by omega)]

/-- Bits read from bytes whose padding is clear pack back into the bytes. -/
theorem packBits_size (bits : Array Bool) (k : Nat) : (packBits bits k).size = k := by
  simp [packBits, ← ByteArray.size_data]

theorem packBits_getElem (bits : Array Bool) (k j : Nat) (h : j < (packBits bits k).size) :
    (packBits bits k)[j] = packByte bits j := by
  simp [packBits, ByteArray.getElem_eq_getElem_data]

theorem packBits_unpack (data : ByteArray) (n : Nat) (hs : data.size = (n + 7) / 8)
    (hp : paddingClear data n = true) : packBits (unpackBits data n) ((n + 7) / 8) = data := by
  apply MerkleBase.ba_ext
  · rw [packBits_size, hs]
  · intro j h₁ h₂
    have hj : j < (n + 7) / 8 := by rw [packBits_size] at h₁; exact h₁
    rw [packBits_getElem, packByte_unpack]
    have hget : data[j]?.getD 0 = data[j] := by simp [h₂]
    rw [hget]
    apply keepAll_self
    by_cases h8 : 8 ≤ n - j * 8
    · left; exact h8
    · right
      have hlast : j = (n + 7) / 8 - 1 := by omega
      have hr : n - j * 8 = n % 8 := by omega
      have hm : n % 8 ≠ 0 := by omega
      unfold paddingClear at hp
      simp only [Bool.or_eq_true, beq_iff_eq, hm, false_or] at hp
      rw [hr, ← hget, hlast]
      simpa using hp

end Ssz.Proofs.Reference.MerkleBits
