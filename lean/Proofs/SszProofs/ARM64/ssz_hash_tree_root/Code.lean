import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_hash_tree_root` (text 6416 to 6692), each checked by the kernel.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i6416 : instrAt 6416 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff80#64)) := by decide +kernel
theorem i6420 : instrAt 6420 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i6424 : instrAt 6424 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i6428 : instrAt 6428 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i6432 : instrAt 6432 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i6436 : instrAt 6436 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i6440 : instrAt 6440 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i6444 : instrAt 6444 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6448 : instrAt 6448 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6452 : instrAt 6452 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6456 : instrAt 6456 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6460 : instrAt 6460 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6464 : instrAt 6464 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000028#64)) := by decide +kernel
theorem i6468 : instrAt 6468 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x14#5) 0x0048#16 0) := by decide +kernel
theorem i6472 : instrAt 6472 = some (Arm64.Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x14#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x14#5) (Reg.gpr 0x09#5)) := by decide +kernel
theorem i6476 : instrAt 6476 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6480 : instrAt 6480 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000040#64)) := by decide +kernel
theorem i6484 : instrAt 6484 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6488 : instrAt 6488 = some (Arm64.Instr.bCond (CondCode.CC) 0x00000000000000b0#64) := by decide +kernel
theorem i6492 : instrAt 6492 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x17#5) 0x060#12 false) := by decide +kernel
theorem i6496 : instrAt 6496 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6500 : instrAt 6500 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6504 : instrAt 6504 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6508 : instrAt 6508 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6512 : instrAt 6512 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6516 : instrAt 6516 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6520 : instrAt 6520 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6524 : instrAt 6524 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6528 : instrAt 6528 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x17#5) 0x008#12 false) := by decide +kernel
theorem i6532 : instrAt 6532 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000020#64)) := by decide +kernel
theorem i6536 : instrAt 6536 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0058#16 0) := by decide +kernel
theorem i6540 : instrAt 6540 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6544 : instrAt 6544 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0018#16 0) := by decide +kernel
theorem i6548 : instrAt 6548 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000008#64)) := by decide +kernel
theorem i6552 : instrAt 6552 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0040#16 0) := by decide +kernel
theorem i6556 : instrAt 6556 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i6560 : instrAt 6560 = some (Arm64.Instr.adr false (Reg.gpr 0x09#5) 0x00000000000006f0#64) := by decide +kernel
theorem i6564 : instrAt 6564 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i6568 : instrAt 6568 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i6572 : instrAt 6572 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i6576 : instrAt 6576 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i6580 : instrAt 6580 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) 0x000#12 false) := by decide +kernel
theorem i6584 : instrAt 6584 = some (Arm64.Instr.condSelect (RegWidth.W64) (CondSelectOp.CSINC) (Reg.gpr 0x0b#5) (Reg.xzr) (Reg.xzr) (CondCode.NE)) := by decide +kernel
theorem i6588 : instrAt 6588 = some (Arm64.Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 63 62) := by decide +kernel
theorem i6592 : instrAt 6592 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i6596 : instrAt 6596 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x17#5) 0x0a0#12 false) := by decide +kernel
theorem i6600 : instrAt 6600 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6604 : instrAt 6604 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6608 : instrAt 6608 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i6612 : instrAt 6612 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x18#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6616 : instrAt 6616 = some (Arm64.Instr.bl 0xfffffffffffff908#64) := by decide +kernel
theorem i6620 : instrAt 6620 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x19#5) (Reg.gpr 0x17#5) 0x100#12 false) := by decide +kernel
theorem i6624 : instrAt 6624 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6628 : instrAt 6628 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x100#12 false) := by decide +kernel
theorem i6632 : instrAt 6632 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000000#64)) := by decide +kernel
theorem i6636 : instrAt 6636 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6640 : instrAt 6640 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x18#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6644 : instrAt 6644 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6648 : instrAt 6648 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i6652 : instrAt 6652 = some (Arm64.Instr.bl 0xfffffffffffffc84#64) := by decide +kernel
theorem i6656 : instrAt 6656 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i6660 : instrAt 6660 = some (Arm64.Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i6664 : instrAt 6664 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0001#16 0) := by decide +kernel
theorem i6668 : instrAt 6668 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i6672 : instrAt 6672 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i6676 : instrAt 6676 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i6680 : instrAt 6680 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i6684 : instrAt 6684 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i6688 : instrAt 6688 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i6692 : instrAt 6692 = some (Arm64.Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

theorem enter_code : EnterCode 6416 128 where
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

theorem leave_code : LeaveCode 6668 128 where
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

end Ssz.ARM64.ssz_hash_tree_root
