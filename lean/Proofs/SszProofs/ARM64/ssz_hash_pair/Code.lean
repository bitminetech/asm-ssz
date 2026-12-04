import SszProofs.ARM64.Copy32

/-!
The decoded words of `ssz_hash_pair` (offset 0 in .text), by kernel computation.
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem enter_code : EnterCode 0 96 where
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

theorem copy_left : CopyCode 36 1#5 10#5 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  rs16 := by decide
  rs17 := by decide
  rd16 := by decide
  rd17 := by decide
  rs31 := by decide
  rd31 := by decide

theorem copy_right : CopyCode 56 2#5 11#5 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  rs16 := by decide
  rs17 := by decide
  rd16 := by decide
  rd17 := by decide
  rs31 := by decide
  rd31 := by decide

theorem leave_code : LeaveCode 88 96 where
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

theorem body_code :
    instrAt 28 = some (.ldr .W64 .X64 false (x 9) (.Offset (x 0) 32#64)) ∧
    instrAt 32 = some (.addSubImm .W64 .ADD (x 10) (x 9) 24#12 false) ∧
    instrAt 52 = some (.addSubImm .W64 .ADD (x 11) (x 10) 32#12 false) ∧
    instrAt 72 = some (.logicalShift .W64 .ORR (x 0) .xzr (x 9) .LSL 0) ∧
    instrAt 76 = some (.logicalShift .W64 .ORR (x 1) .xzr (x 3) .LSL 0) ∧
    instrAt 84 = some (.moveWide .W64 .MOVZ (x 0) 0#16 0) := by decide +kernel

theorem body_plain : ∀ o ∈ [28, 32, 52, 72, 76, 84],
    relocations.any (·.offset == o) = false := by decide +kernel

theorem call_site : relocations.any (·.offset == 80) = true := by decide +kernel

end Ssz.ARM64.ssz_hash_pair
