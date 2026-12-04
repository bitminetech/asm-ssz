import SszProofs.ARM64.ssz_decode_value.LeafA5

/-!
Group (a): `PathA stB` for the bound `stB` of `Paths`, given `NestFit` (`path_a_fit`):
the dispatch at 5276 (`path_a_of`), the leaf head (`leaf_head`, 5336 to OLD1664) and the rest
of the leaf (`leaf_rest`, 5368 to 5468).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.Contract.DecodeValue

set_option maxHeartbeats 4000000

theorem stB_ge70 (m : Bytes) (a : Args) : 2 ^ 70 ≤ stB m a :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) (stB_big m a)

theorem stB_ge256 (m : Bytes) (a : Args) : 256 ≤ stB m a :=
  Nat.le_trans (by decide) (stB_ge70 m a)

/-- **Group (a)** given `NestFit`. -/
theorem path_a_fit (fit : NestFit) : PathA stB := by
  apply path_a_of fit
  intro e m a he adm j288
  have A : Adm e m a := adm
  exact leaf_head stB_ge256 he A (leaf_rest stB_ge70 he A j288)

end Ssz.ARM64.ssz_decode_value
