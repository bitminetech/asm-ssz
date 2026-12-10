import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 3376 to 3659, each checked by the kernel
(regenerated 2026-12-10 from the final fixed image (carry zero copy, saturating index adds); no word is a relocation).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

theorem i3376 : instrAt 3376 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffff30#64)) := by decide +kernel
theorem i3380 : instrAt 3380 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by decide +kernel
theorem i3384 : instrAt 3384 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i3388 : instrAt 3388 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i3392 : instrAt 3392 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i3396 : instrAt 3396 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i3400 : instrAt 3400 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i3404 : instrAt 3404 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3408 : instrAt 3408 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3412 : instrAt 3412 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3416 : instrAt 3416 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3420 : instrAt 3420 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3424 : instrAt 3424 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3428 : instrAt 3428 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000028#64)) := by decide +kernel
theorem i3432 : instrAt 3432 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x14#5) 0x0048#16 0) := by decide +kernel
theorem i3436 : instrAt 3436 = some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.MADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x09#5)) := by decide +kernel
theorem i3440 : instrAt 3440 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3444 : instrAt 3444 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x18#5) 0x00000000000003e4#64) := by decide +kernel
theorem i3448 : instrAt 3448 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x18#5) 0x001#12 false) := by decide +kernel
theorem i3452 : instrAt 3452 = some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000003d4#64) := by decide +kernel
theorem i3456 : instrAt 3456 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3460 : instrAt 3460 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x19#5) 0x0000000000000040#64)) := by decide +kernel
theorem i3464 : instrAt 3464 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3468 : instrAt 3468 = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x00000000000003bc#64) := by decide +kernel
theorem i3472 : instrAt 3472 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x17#5) 0x060#12 false) := by decide +kernel
theorem i3476 : instrAt 3476 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3480 : instrAt 3480 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3484 : instrAt 3484 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3488 : instrAt 3488 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000018#64)) := by decide +kernel
theorem i3492 : instrAt 3492 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3496 : instrAt 3496 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3500 : instrAt 3500 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3504 : instrAt 3504 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i3508 : instrAt 3508 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x17#5) 0x008#12 false) := by decide +kernel
theorem i3512 : instrAt 3512 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000020#64)) := by decide +kernel
theorem i3516 : instrAt 3516 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0a#5) 0x0058#16 0) := by decide +kernel
theorem i3520 : instrAt 3520 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3524 : instrAt 3524 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0a#5) 0x0018#16 0) := by decide +kernel
theorem i3528 : instrAt 3528 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x09#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3532 : instrAt 3532 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0a#5) 0x0040#16 0) := by decide +kernel
theorem i3536 : instrAt 3536 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3540 : instrAt 3540 = some (Arm64.Instr.adr false (Arm64.Reg.gpr 0x09#5) 0x00000000000017dc#64) := by decide +kernel
theorem i3544 : instrAt 3544 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i3548 : instrAt 3548 = some (Arm64.Instr.dataProc1 (Arm64.RegWidth.W64) (Arm64.DataProc1Op.CLZ) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x18#5)) := by decide +kernel
theorem i3552 : instrAt 3552 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0a#5) 0x003f#16 0) := by decide +kernel
theorem i3556 : instrAt 3556 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3560 : instrAt 3560 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i3564 : instrAt 3564 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i3568 : instrAt 3568 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i3572 : instrAt 3572 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x19#5) 0x0000000000000018#64)) := by decide +kernel
theorem i3576 : instrAt 3576 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0a#5) 0x000#12 false) := by decide +kernel
theorem i3580 : instrAt 3580 = some (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSINC) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.CondCode.NE)) := by decide +kernel
theorem i3584 : instrAt 3584 = some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 63 62) := by decide +kernel
theorem i3588 : instrAt 3588 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i3592 : instrAt 3592 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x17#5) 0x0a0#12 false) := by decide +kernel
theorem i3596 : instrAt 3596 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3600 : instrAt 3600 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x19#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3604 : instrAt 3604 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.sp) 0x060#12 false) := by decide +kernel
theorem i3608 : instrAt 3608 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3612 : instrAt 3612 = some (Arm64.Instr.bl 0xfffffffffffff264#64) := by decide +kernel
theorem i3616 : instrAt 3616 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x17#5) 0x100#12 false) := by decide +kernel
theorem i3620 : instrAt 3620 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3624 : instrAt 3624 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x100#12 false) := by decide +kernel
theorem i3628 : instrAt 3628 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3632 : instrAt 3632 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x1b#5) 0x0000#16 0) := by decide +kernel
theorem i3636 : instrAt 3636 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3640 : instrAt 3640 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x09#5) 0x00000000000002d4#64) := by decide +kernel
theorem i3644 : instrAt 3644 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000030#64)) := by decide +kernel
theorem i3648 : instrAt 3648 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0a#5) 0x00000000000000a0#64) := by decide +kernel
theorem i3652 : instrAt 3652 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x001#12 false) := by decide +kernel
theorem i3656 : instrAt 3656 = some (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x09#5)) := by decide +kernel

/-- ENTER 112: a 208-byte frame. -/
theorem enter_code : EnterCode 3376 208 where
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

end Ssz.ARM64.ssz_build_proof
