import SszProofs.Reference.EncodeComposesBytes

/-!
The `BitList` delimiter of the encode walk (`markDelimiter`) gives EthLib's
`packBitsDelimited` of the bits the reader reads, when the padding bits are clear.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBits

/-- Bit `o` of `x` kept when `o < r`, and bit `r` set. -/
def keepD (x : UInt8) (r o : Nat) : UInt8 :=
  if ((decide (o < r) && ((x >>> UInt8.ofNat o) &&& 1 == 1)) || decide (o = r)) then
    (1 : UInt8) <<< UInt8.ofNat o else 0

def keepDAll (x : UInt8) (r : Nat) : UInt8 :=
  keepD x r 0 ||| keepD x r 1 ||| keepD x r 2 ||| keepD x r 3 ||| keepD x r 4 ||| keepD x r 5 |||
    keepD x r 6 ||| keepD x r 7

theorem keepDAll_table : ∀ n, n < 256 → ∀ r, r < 9 →
    (r = 8 ∨ (UInt8.ofNat n >>> UInt8.ofNat r == 0) = true) →
      keepDAll (UInt8.ofNat n) r = if r = 8 then UInt8.ofNat n else UInt8.ofNat n ||| ((1 : UInt8) <<< UInt8.ofNat r) := by
  decide +kernel

theorem keepDAll_min (x : UInt8) (r : Nat) (h : 8 ≤ r) : keepDAll x r = keepDAll x 8 := by
  simp only [keepDAll, keepD]
  simp [show 0 < r by omega, show 1 < r by omega, show 2 < r by omega, show 3 < r by omega,
    show 4 < r by omega, show 5 < r by omega, show 6 < r by omega, show 7 < r by omega,
    show ¬0 = r by omega, show ¬1 = r by omega, show ¬2 = r by omega, show ¬3 = r by omega,
    show ¬4 = r by omega, show ¬5 = r by omega, show ¬6 = r by omega, show ¬7 = r by omega]

theorem keepDAll_high (x : UInt8) (r : Nat) (h : 8 ≤ r) : keepDAll x r = x := by
  rw [keepDAll_min x r h]
  have hx : UInt8.ofNat x.toNat = x := UInt8.ofNat_toNat
  have := keepDAll_table x.toNat x.toNat_lt 8 (by omega) (Or.inl rfl)
  rw [hx] at this; simpa using this

theorem keepDAll_low (x : UInt8) (r : Nat) (h : r < 8) (hp : (x >>> UInt8.ofNat r == 0) = true) :
    keepDAll x r = x ||| ((1 : UInt8) <<< UInt8.ofNat r) := by
  have hx : UInt8.ofNat x.toNat = x := UInt8.ofNat_toNat
  have := keepDAll_table x.toNat x.toNat_lt r (by omega) (Or.inr (by rw [hx]; exact hp))
  rw [hx, if_neg (by omega)] at this; exact this

theorem unpack_size (data : ByteArray) (n : Nat) : (unpackBits data n).size = n := by
  simp [unpackBits]

theorem push_get (data : ByteArray) (n j o : Nat) (ho : o < 8) (hj : j * 8 ≤ n) :
    ((unpackBits data n).push true)[j * 8 + o]?.getD false =
      ((decide (o < n - j * 8) && ((data[j]?.getD 0 >>> UInt8.ofNat o) &&& 1 == 1)) || decide (o = n - j * 8)) := by
  rw [Array.getElem?_push, unpack_size]
  by_cases h : j * 8 + o = n
  · have hd : decide (o = n - j * 8) = true := by simp; omega
    rw [if_pos h, hd]; simp
  · rw [if_neg h]
    have := unpack_get data n j o ho
    rw [this]; simp [show ¬o = n - j * 8 by omega]

theorem packByte_push (data : ByteArray) (n j : Nat) (hj : j * 8 ≤ n) :
    packByte ((unpackBits data n).push true) j = keepDAll (data[j]?.getD 0) (n - j * 8) := by
  simp only [packByte, keepDAll, keepD]
  rw [push_get data n j 0 (by omega) hj, push_get data n j 1 (by omega) hj, push_get data n j 2 (by omega) hj,
    push_get data n j 3 (by omega) hj, push_get data n j 4 (by omega) hj, push_get data n j 5 (by omega) hj,
    push_get data n j 6 (by omega) hj, push_get data n j 7 (by omega) hj]

theorem set!_size (a : ByteArray) (k : Nat) (v : UInt8) : (a.set! k v).size = a.size := by
  rcases a with ⟨a⟩; simp [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds]

theorem set!_get (a : ByteArray) (k i : Nat) (v : UInt8) (h : i < (a.set! k v).size) :
    (a.set! k v)[i] = if k = i then v else a[i]'(by rw [set!_size] at h; exact h) := by
  rcases a with ⟨a⟩
  have hi : i < a.size := by simpa [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds] using h
  simp only [ByteArray.set!, ByteArray.getElem_eq_getElem_data, Array.set!_eq_setIfInBounds]
  exact Array.getElem_setIfInBounds hi

theorem push_getElem (a : ByteArray) (v : UInt8) (i : Nat) (h : i < (a.push v).size) :
    (a.push v)[i] = if h' : i < a.size then a[i] else v := by
  rcases a with ⟨a⟩
  simp only [ByteArray.push, ByteArray.getElem_eq_getElem_data]
  rw [Array.getElem_push]
  rfl

/-- The walk's delimiter is EthLib's delimited packing. -/
theorem markDelimiter_eq (out data : ByteArray) (cnt : Nat) (hs : data.size = (cnt + 7) / 8)
    (hp : paddingClear data cnt = true) :
    markDelimiter (out ++ data) cnt = out ++ packBitsDelimited (unpackBits data cnt) := by
  have hsa : (out ++ data).size = out.size + data.size := ByteArray.size_append
  unfold packBitsDelimited
  rw [unpack_size]
  apply MerkleBase.ba_ext
  · unfold markDelimiter
    split
    · rw [ByteArray.size_push, ByteArray.size_append, ByteArray.size_append, packBits_size, hs]; omega
    · rw [set!_size, ByteArray.size_append, ByteArray.size_append, packBits_size, hs]; omega
  · intro i h₁ h₂
    have hsz : (out ++ packBits ((unpackBits data cnt).push true) ((cnt + 8) / 8)).size = out.size + (cnt + 8) / 8 := by
      rw [ByteArray.size_append, packBits_size]
    by_cases hi : i < out.size
    · rw [ByteArray.getElem_append_left hi]
      unfold markDelimiter
      split
      · rw [push_getElem, dif_pos (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_left hi]
      · rw [set!_get, if_neg (by rw [ByteArray.size_append, hs]; omega), ByteArray.getElem_append_left hi]
    · rw [ByteArray.getElem_append_right (by omega), packBits_getElem]
      have hj : (i - out.size) * 8 ≤ cnt := by rw [hsz] at h₂; omega
      rw [packByte_push data cnt _ hj]
      unfold markDelimiter
      split
      · rename_i h0
        rw [push_getElem]
        split
        · rename_i hlt
          rw [ByteArray.getElem_append_right (by omega)]
          rw [ByteArray.size_append] at hlt
          have hd : i - out.size < data.size := by omega
          rw [keepDAll_high _ _ (by omega)]
          simp [hd]
        · rename_i hge
          rw [ByteArray.size_append] at hge
          have he : i - out.size = data.size := by rw [hsz] at h₂; omega
          rw [he, show cnt - data.size * 8 = 0 by omega]
          simp
          decide
      · rename_i h0
        rw [set!_get]
        split
        · rename_i hL
          have he : i - out.size = data.size - 1 := by omega
          have hd : data.size - 1 < data.size := by omega
          rw [he, show cnt - (data.size - 1) * 8 = cnt % 8 by omega,
            keepDAll_low _ _ (by omega) ?_]
          · rw [getElem!_pos (out ++ data) _ (by rw [ByteArray.size_append]; omega),
              ByteArray.getElem_append_right (by omega)]
            simp [show out.size + data.size - 1 - out.size = data.size - 1 by omega, hd]
          · unfold paddingClear at hp
            simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or] at hp
            rw [hs] at hd ⊢
            simpa using hp
        · rename_i hL
          rw [ByteArray.getElem_append_right (by omega)]
          have hd : i - out.size < data.size := by rw [hsz] at h₂; omega
          rw [keepDAll_high _ _ (by omega)]
          simp [hd]

end Ssz.Proofs.Reference.EncodeComposes
