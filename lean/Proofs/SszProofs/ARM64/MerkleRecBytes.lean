import SszProofs.ARM64.MerkleRecStep2
import SszReference.Reference.LevelWalk

/-!
The 32 length bytes that `ssz_level_root` stores on its stack before the mix-in:
a doubleword `length` and three zero doublewords read back as `mixinBytes length`.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

theorem byte_of_extract (len t : Nat) (hlen : len < 2 ^ 64) (ht : t < 8) :
    (⟨(BitVec.ofNat 64 len).extractLsb' (8 * t) 8⟩ : UInt8) = UInt8.ofNat (len / 256 ^ t) := by
  apply UInt8.toNat.inj
  simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen, Nat.shiftRight_eq_div_pow,
    show (256 : Nat) ^ t = 2 ^ (8 * t) by rw [Nat.pow_mul]]

/-- Byte `t` of four doublewords `v0`, `0`, `0`, `0` written at `x`. -/
theorem mixin_byte (M : Arm64.Memory) (x : BitVec 64) (len t : Nat) (hlen : len < 2 ^ 64) (ht : t < 32) :
    (⟨((((M.write64 x (BitVec.ofNat 64 len)).write64 (x + 8#64) 0#64).write64 (x + 16#64) 0#64).write64
      (x + 24#64) 0#64).read8 (x + BitVec.ofNat 64 t)⟩ : UInt8) =
      if t < 8 then UInt8.ofNat (len / 256 ^ t) else 0 := by
  have sep : ∀ c d : Nat, c < 32 → d < 32 → (d ≤ c → c < d + 8 → False) → ¬Within (x + BitVec.ofNat 64 d) 8 (x + BitVec.ofNat 64 c) := by
    intro c d hc hd h hw
    unfold Within at hw
    have e : x + BitVec.ofNat 64 c - (x + BitVec.ofNat 64 d) = BitVec.ofNat 64 c - BitVec.ofNat 64 d := by bv_omega
    rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hw
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)] at hw
    by_cases hdc : d ≤ c
    · have e2 : (2 ^ 64 - d + c) % 2 ^ 64 = c - d := by
        rw [show 2 ^ 64 - d + c = (c - d) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e2] at hw; exact h hdc (by omega)
    · have : (2 ^ 64 - d + c) % 2 ^ 64 = 2 ^ 64 - d + c := Nat.mod_eq_of_lt (by omega)
      rw [this] at hw; omega
  have at' : ∀ (N : Arm64.Memory) (d : Nat) (v : BitVec 64), d < 32 → d ≤ t → t < d + 8 →
      (N.write64 (x + BitVec.ofNat 64 d) v).read8 (x + BitVec.ofNat 64 t) = v.extractLsb' (8 * (t - d)) 8 := by
    intro N d v hd h1 h2
    have e : x + BitVec.ofNat 64 t = x + BitVec.ofNat 64 d + BitVec.ofNat 64 (t - d) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [e]; exact read8_write64_at _ _ _ _ (by omega)
  have out' : ∀ (N : Arm64.Memory) (d : Nat) (v : BitVec 64), d < 32 → (d ≤ t → t < d + 8 → False) →
      (N.write64 (x + BitVec.ofNat 64 d) v).read8 (x + BitVec.ofNat 64 t) = N.read8 (x + BitVec.ofNat 64 t) :=
    fun N d v hd h => read8_write64_out _ _ _ _ (sep t d ht hd h)
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have e24 : (24#64 : BitVec 64) = BitVec.ofNat 64 24 := rfl
  rw [e8, e16, e24]
  by_cases h8 : t < 8
  · rw [if_pos h8, out' _ 24 _ (by omega) (by omega), out' _ 16 _ (by omega) (by omega),
      out' _ 8 _ (by omega) (by omega)]
    rw [read8_write64_at _ _ _ _ h8]
    exact byte_of_extract len t hlen h8
  · rw [if_neg h8]
    by_cases h24 : 24 ≤ t
    · rw [at' _ 24 _ (by omega) h24 (by omega)]; simp
    · rw [out' _ 24 _ (by omega) (by omega)]
      by_cases h16 : 16 ≤ t
      · rw [at' _ 16 _ (by omega) h16 (by omega)]; simp
      · rw [out' _ 16 _ (by omega) (by omega), at' _ 8 _ (by omega) (by omega) (by omega)]; simp

end Ssz.ARM64.MerkleRec
