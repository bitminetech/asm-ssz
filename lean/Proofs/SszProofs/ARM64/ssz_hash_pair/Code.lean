import SszProofs.ARM64.Copy32

/-!
The decoded words of `ssz_hash_pair` (offset 4704 in .text), by kernel computation.
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem enter_code : EnterCode 4704 96 where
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

theorem copy_left : CopyCode 4740 1#5 10#5 where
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

theorem copy_right : CopyCode 4760 2#5 11#5 where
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

theorem leave_code : LeaveCode 4792 96 where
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
    instrAt 4732 = some (.ldr .W64 .X64 false (x 9) (.Offset (x 0) 32#64)) ∧
    instrAt 4736 = some (.addSubImm .W64 .ADD (x 10) (x 9) 24#12 false) ∧
    instrAt 4756 = some (.addSubImm .W64 .ADD (x 11) (x 10) 32#12 false) ∧
    instrAt 4776 = some (.logicalShift .W64 .ORR (x 0) .xzr (x 9) .LSL 0) ∧
    instrAt 4780 = some (.logicalShift .W64 .ORR (x 1) .xzr (x 3) .LSL 0) ∧
    instrAt 4788 = some (.moveWide .W64 .MOVZ (x 0) 0#16 0) := by decide +kernel

theorem body_plain : ∀ o ∈ [4732, 4736, 4756, 4776, 4780, 4788],
    relocations.any (·.offset == o) = false := by decide +kernel

theorem call_site : relocations.any (·.offset == 4784) = true := by decide +kernel

end Ssz.ARM64.ssz_hash_pair
