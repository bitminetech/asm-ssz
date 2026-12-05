import SszProofs.ARM64.ssz_encode_value.PComp3

/-!
Output bytes with holes: `OutH M o bs H` says the bytes of `bs` sit at `o` in `M`
except at the indices `H` (offsets not written yet). Lemmas for an offset patch
(`outH_patch`, with the bytes of a 4-byte store `w32_byte`), an appended child
encoding (`outH_append`), bytes kept (`outH_congr`), and no hole left (`outH_holds`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Layout (byteAt HoldsBytes)
open Ssz.Reference (patchOffset u32Bytes)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OutH (M : Bytes) (o : Nat) (bs : ByteArray) (H : Nat → Prop) : Prop :=
  ∀ i (h : i < bs.size), ¬H i → byteAt M (o + i) = bs[i]

theorem outH_holds {M : Bytes} {o : Nat} {bs : ByteArray} {H : Nat → Prop} (h : OutH M o bs H)
    (hn : ∀ i, i < bs.size → ¬H i) : HoldsBytes M o bs :=
  fun i => h i.val i.isLt (hn _ i.isLt)

theorem outH_congr {M M' : Bytes} {o : Nat} {bs : ByteArray} {H : Nat → Prop} (h : OutH M o bs H)
    (hs : ∀ i, i < bs.size → ¬H i → M' (BitVec.ofNat 64 (o + i)) = M (BitVec.ofNat 64 (o + i))) :
    OutH M' o bs H := by
  intro i hi hh
  have := h i hi hh
  unfold byteAt at this ⊢
  rw [hs i hi hh]; exact this

theorem outH_append {M : Bytes} {o : Nat} {p q : ByteArray} {H : Nat → Prop} (h : OutH M o p H)
    (hq : HoldsBytes M (o + p.size) q) : OutH M o (p ++ q) H := by
  intro i hi hh
  by_cases hl : i < p.size
  · rw [ByteArray.getElem_append_left hl]; exact h i hl hh
  · rw [ByteArray.getElem_append_right (by omega)]
    have hl2 : i - p.size < q.size := by
      have h2 : (p ++ q).size = p.size + q.size := ByteArray.size_append; omega
    have := hq ⟨i - p.size, hl2⟩
    simp only at this
    rw [show o + p.size + (i - p.size) = o + i by omega] at this
    exact this

theorem patch_size' (o : ByteArray) (at_ v : Nat) (h : at_ + 4 ≤ o.size) : (patchOffset o at_ v).size = o.size :=
  Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size_eq o at_ v h

theorem patch_get (o : ByteArray) (at_ v i : Nat) (hat : at_ + 4 ≤ o.size) (hi : i < (patchOffset o at_ v).size) :
    (patchOffset o at_ v)[i] = if h : at_ ≤ i ∧ i < at_ + 4 then (u32Bytes v)[i - at_]'(by
      rw [Ssz.Proofs.Reference.CallSite.EncodeChild.u32Bytes_size]; omega)
      else o[i]'(by rw [patch_size' o at_ v hat] at hi; exact hi) := by
  have s1 : (o.extract 0 at_).size = at_ := by simp [ByteArray.size_extract]; omega
  have s2 : (u32Bytes v).size = 4 := Ssz.Proofs.Reference.CallSite.EncodeChild.u32Bytes_size v
  have middle : (o.extract 0 at_ ++ u32Bytes v).size = at_ + 4 := by rw [ByteArray.size_append, s1, s2]
  unfold patchOffset at hi ⊢
  split
  · rename_i h
    erw [ByteArray.getElem_append_left (show i < (o.extract 0 at_ ++ u32Bytes v).size by omega),
      ByteArray.getElem_append_right (show (o.extract 0 at_).size ≤ i by omega)]
    simp only [s1]
  · rename_i h
    by_cases hl : i < at_
    · erw [ByteArray.getElem_append_left (show i < (o.extract 0 at_ ++ u32Bytes v).size by omega),
        ByteArray.getElem_append_left (show i < (o.extract 0 at_).size by omega), ByteArray.getElem_extract]
      simp
    · erw [ByteArray.getElem_append_right (show (o.extract 0 at_ ++ u32Bytes v).size ≤ i by omega),
        ByteArray.getElem_extract]
      congr 1
      rw [middle]; omega

theorem outH_patch {M M' : Bytes} {o : Nat} {bs : ByteArray} {H H' : Nat → Prop} {at_ v : Nat}
    (h : OutH M o bs H) (hat : at_ + 4 ≤ bs.size)
    (hb : ∀ j (hj : j < 4), M' (BitVec.ofNat 64 (o + at_ + j)) =
      ((u32Bytes v)[j]'(by rw [Ssz.Proofs.Reference.CallSite.EncodeChild.u32Bytes_size]; exact hj)).toBitVec)
    (hrest : ∀ i, i < bs.size → ¬(at_ ≤ i ∧ i < at_ + 4) → M' (BitVec.ofNat 64 (o + i)) = M (BitVec.ofNat 64 (o + i)))
    (hH : ∀ i, ¬H' i → ¬(at_ ≤ i ∧ i < at_ + 4) → ¬H i) :
    OutH M' o (patchOffset bs at_ v) H' := by
  intro i hi hh
  rw [patch_get bs at_ v i hat hi]
  have hi' : i < bs.size := by rw [patch_size' bs at_ v hat] at hi; exact hi
  split
  · rename_i hin
    unfold byteAt
    rw [show o + i = o + at_ + (i - at_) by omega, hb (i - at_) (by omega)]
  · rename_i hin
    have := h i hi' (hH i hh hin)
    unfold byteAt at this ⊢
    rw [hrest i hi' hin]; exact this

theorem w32_out (mem : Arm64.Memory) (A : BitVec 64) (w : BitVec 32) {p : BitVec 64} (hp : ¬Within A 4 p) :
    (mem.write32 A w).read8 p = mem.read8 p := by
  have n := fun k (hk : k < 4) => ne_of_not_within hp hk
  simp only [Arm64.Memory.write32, read8_write8]
  rw [if_neg (n 3 (by omega)), if_neg (n 2 (by omega)), if_neg (n 1 (by omega)),
    if_neg (by have := n 0 (by omega); simpa using this)]

theorem w32_byte (mem : Arm64.Memory) (A : BitVec 64) (x : Nat) (j : Nat) (hj : j < 4) :
    (mem.write32 A ((BitVec.ofNat 64 x).truncate 32)).read8 (A + BitVec.ofNat 64 j) =
      ((u32Bytes x)[j]'(by rw [Ssz.Proofs.Reference.CallSite.EncodeChild.u32Bytes_size]; exact hj)).toBitVec := by
  have ne : ∀ a b : Nat, a < 4 → b < 4 → a ≠ b → A + BitVec.ofNat 64 a ≠ A + BitVec.ofNat 64 b := by
    intro a b ha hb hab h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at this
    have := A.isLt
    omega
  simp only [u32Bytes, ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn]
  simp only [Arm64.Memory.write32, read8_write8]
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [if_neg (ne 0 3 (by omega) (by omega) (by omega)), if_neg (ne 0 2 (by omega) (by omega) (by omega)),
      if_neg (ne 0 1 (by omega) (by omega) (by omega)), if_pos (by rfl)]
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, UInt8.toBitVec_ofNat']
  · rw [if_neg (ne 1 3 (by omega) (by omega) (by omega)), if_neg (ne 1 2 (by omega) (by omega) (by omega)),
      if_pos (by rfl)]
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, UInt8.toBitVec_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [if_neg (ne 2 3 (by omega) (by omega) (by omega)), if_pos (by rfl)]
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, UInt8.toBitVec_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [if_pos (by rfl)]
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, UInt8.toBitVec_ofNat, Nat.shiftRight_eq_div_pow]
    omega

end Ssz.ARM64.ssz_encode_value
