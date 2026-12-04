import SszReference.Reference.ValueLevelWalk

/-! Two small bounds that the other files of this folder need (own copies, so this folder
does not import the `Merkle*` proof chain). -/
namespace Ssz.X86_64.ssz_value_level.Base
open Crypto.Baseline Ssz.Layout Ssz.Reference

theorem readLE_lt (m : Memory) : ∀ (w p : Nat), readLE m p w < 2 ^ (8 * w)
  | 0, p => by simp [readLE]
  | w + 1, p => by
    show (byteAt m p).toNat + 256 * readLE m (p + 1) w < _
    have ih := readLE_lt m w (p + 1)
    have hb := (byteAt m p).toNat_lt
    have hp : 2 ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hp]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := readLE_lt m 8 a

theorem bitLength_le (x : Nat) (h : x < 2 ^ 64) : bitLength x ≤ 64 := by
  unfold bitLength
  split
  · omega
  · have := (Nat.log2_lt (by omega)).mpr h
    omega

end Ssz.X86_64.ssz_value_level.Base
