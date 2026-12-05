import SszProofs.ARM64.Copy32

/-!
The decoded words of `ssz_verify_merkle_proof` (offset 3264, 364 bytes in
.text), by kernel computation. The function has a 224-byte frame (ENTER 128).
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem enter_code : EnterCode 3264 224 where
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

theorem leave_code : LeaveCode 3600 224 where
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

/-- `COPY32 x9, x0`: the leaf into the node. -/
theorem copy_leaf : CopyCode 3348 0#5 9#5 where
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

/-- Bit set: `COPY32 x9, x19`, the branch node on the left. -/
theorem copy_set1 : CopyCode 3424 19#5 9#5 where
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

/-- Bit set: `COPY32 x10, x11`, the node on the right. -/
theorem copy_set2 : CopyCode 3440 11#5 10#5 where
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

/-- Bit clear: `COPY32 x9, x11`, the node on the left. -/
theorem copy_clear1 : CopyCode 3460 11#5 9#5 where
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

/-- Bit clear: `COPY32 x10, x19`, the branch node on the right. -/
theorem copy_clear2 : CopyCode 3476 19#5 10#5 where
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

/-- The checks of the index and the branch length. -/
theorem check_code :
    instrAt 3292 = some (.ldr .W64 .X64 false (x 21) (.Offset (x 2) 0#64)) ∧
    instrAt 3296 = some (.cbz .W64 false (x 21) 0x11c#64) ∧
    instrAt 3300 = some (.dataProc1 .W64 .CLZ (x 9) (x 21)) ∧
    instrAt 3304 = some (.moveWide .W64 .MOVZ (x 10) 63#16 0) ∧
    instrAt 3308 = some (.addSubShift .W64 .SUB (x 10) (x 10) (x 9) .LSL 0) ∧
    instrAt 3312 = some (.cbz .W64 false (x 10) 0x114#64) ∧
    instrAt 3316 = some (.ldr .W64 .X64 false (x 20) (.Offset (x 1) 16#64)) ∧
    instrAt 3320 = some (.addSubShift .W64 .SUBS .xzr (x 20) (x 10) .LSL 0) ∧
    instrAt 3324 = some (.bCond .NE 0x110#64) := by decide +kernel

/-- The setup before the loop. -/
theorem setup_code :
    instrAt 3328 = some (.ldr .W64 .X64 false (x 9) (.Offset (x 1) 8#64)) ∧
    instrAt 3332 = some (.addSubShift .W64 .ADD (x 19) (x 1) (x 9) .LSL 0) ∧
    instrAt 3336 = some (.logicalShift .W64 .ORR (x 22) .xzr (x 3) .LSL 0) ∧
    instrAt 3340 = some (.logicalShift .W64 .ORR (x 23) .xzr (x 4) .LSL 0) ∧
    instrAt 3344 = some (.addSubImm .W64 .ADD (x 9) .sp 184#12 false) ∧
    instrAt 3364 = some (.addSubImm .W64 .ADD (x 9) .sp 96#12 false) ∧
    instrAt 3368 = some (.moveWide .W64 .MOVZ (x 10) 88#16 0) ∧
    instrAt 3372 = some (.str .X64 (x 10) (.Offset (x 9) 0#64)) ∧
    instrAt 3376 = some (.moveWide .W64 .MOVZ (x 10) 24#16 0) ∧
    instrAt 3380 = some (.str .X64 (x 10) (.Offset (x 9) 8#64)) ∧
    instrAt 3384 = some (.moveWide .W64 .MOVZ (x 10) 64#16 0) ∧
    instrAt 3388 = some (.str .X64 (x 10) (.Offset (x 9) 16#64)) ∧
    instrAt 3392 = some (.moveWide .W64 .MOVZ (x 24) 0#16 0) := by decide +kernel

/-- The loop head and the loop body outside the copies. -/
theorem loop_code :
    instrAt 3396 = some (.addSubShift .W64 .SUBS .xzr (x 24) (x 20) .LSL 0) ∧
    instrAt 3400 = some (.bCond .CS 0x74#64) ∧
    instrAt 3404 = some (.addSubImm .W64 .ADD (x 9) .sp 120#12 false) ∧
    instrAt 3408 = some (.addSubImm .W64 .ADD (x 10) .sp 152#12 false) ∧
    instrAt 3412 = some (.addSubImm .W64 .ADD (x 11) .sp 184#12 false) ∧
    instrAt 3416 = some (.dataProc2 .W64 .LSRV (x 12) (x 21) (x 24)) ∧
    instrAt 3420 = some (.tbz .W32 false (x 12) 0 0x28#64) ∧
    instrAt 3456 = some (.b 0x24#64) ∧
    instrAt 3492 = some (.addSubImm .W64 .ADD (x 0) .sp 96#12 false) ∧
    instrAt 3496 = some (.addSubImm .W64 .ADD (x 1) .sp 184#12 false) ∧
    instrAt 3504 = some (.addSubImm .W64 .ADD (x 19) (x 19) 32#12 false) ∧
    instrAt 3508 = some (.addSubImm .W64 .ADD (x 24) (x 24) 1#12 false) ∧
    instrAt 3512 = some (.b 0xffffffffffffff8c#64) := by decide +kernel

/-- The comparison with the root and the exits. -/
theorem final_code :
    instrAt 3516 = some (.ldp .W64 false (x 9) (x 10) (.Offset .sp 184#64)) ∧
    instrAt 3520 = some (.ldp .W64 false (x 11) (x 12) (.Offset (x 22) 0#64)) ∧
    instrAt 3524 = some (.logicalShift .W64 .EOR (x 9) (x 9) (x 11) .LSL 0) ∧
    instrAt 3528 = some (.logicalShift .W64 .EOR (x 10) (x 10) (x 12) .LSL 0) ∧
    instrAt 3532 = some (.logicalShift .W64 .ORR (x 9) (x 9) (x 10) .LSL 0) ∧
    instrAt 3536 = some (.ldp .W64 false (x 10) (x 11) (.Offset .sp 200#64)) ∧
    instrAt 3540 = some (.ldp .W64 false (x 12) (x 13) (.Offset (x 22) 16#64)) ∧
    instrAt 3544 = some (.logicalShift .W64 .EOR (x 10) (x 10) (x 12) .LSL 0) ∧
    instrAt 3548 = some (.logicalShift .W64 .EOR (x 11) (x 11) (x 13) .LSL 0) ∧
    instrAt 3552 = some (.logicalShift .W64 .ORR (x 10) (x 10) (x 11) .LSL 0) ∧
    instrAt 3556 = some (.logicalShift .W64 .ORR (x 9) (x 9) (x 10) .LSL 0) ∧
    instrAt 3560 = some (.addSubImm .W64 .SUBS .xzr (x 9) 0#12 false) ∧
    instrAt 3564 = some (.condSelect .W64 .CSINC (x 9) .xzr .xzr .NE) ∧
    instrAt 3568 = some (.str .X64 (x 9) (.Offset (x 23) 0#64)) ∧
    instrAt 3572 = some (.moveWide .W64 .MOVZ (x 0) 0#16 0) ∧
    instrAt 3576 = some (.b 0x18#64) ∧
    instrAt 3580 = some (.moveWide .W64 .MOVZ (x 0) 24#16 0) ∧
    instrAt 3584 = some (.b 0x10#64) ∧
    instrAt 3588 = some (.moveWide .W64 .MOVZ (x 0) 29#16 0) ∧
    instrAt 3592 = some (.b 0x8#64) ∧
    instrAt 3596 = some (.moveWide .W64 .MOVZ (x 0) 30#16 0) := by decide +kernel

/-- Every word of the function but the BL is a plain word. -/
theorem plain_words : ∀ k, k < 91 → 3264 + 4 * k ≠ 3500 → relocations.any (·.offset == 3264 + 4 * k) = false := by
  decide +kernel

theorem plain_at (o : Nat) (h1 : 3264 ≤ o) (h2 : o < 3628) (h4 : o % 4 = 0) (h : o ≠ 3500) :
    relocations.any (·.offset == o) = false := by
  have := plain_words ((o - 3264) / 4) (by omega) (by omega)
  rwa [show 3264 + 4 * ((o - 3264) / 4) = o by omega] at this

theorem call_site : relocations.any (·.offset == 3500) = true := by decide +kernel

end Ssz.ARM64.ssz_verify_merkle_proof
