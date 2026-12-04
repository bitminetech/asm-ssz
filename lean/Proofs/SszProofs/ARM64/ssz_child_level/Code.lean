import SszProofs.ARM64.TraceMacros

/-!
The ENTER and LEAVE words of `ssz_child_level` (text offset 624): `ENTER 32`
saves X29, X30 and X19 to X28 in a 128-byte frame (624 to 648), `LEAVE`
restores them and returns (940 to 964). The other words are in
`ssz_value_level/Code.lean` (`i652` to `i936`).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem enter_code : EnterCode 624 128 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel
  i5 := by decide +kernel
  i6 := by decide +kernel

theorem leave_code : LeaveCode 940 128 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel
  i5 := by decide +kernel
  i6 := by decide +kernel

end Ssz.ARM64.ssz_child_level
