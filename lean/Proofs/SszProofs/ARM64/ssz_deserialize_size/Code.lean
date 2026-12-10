import SszProofs.ARM64.ssz_deserialize_size.QStepX

/-!
The decoded words of `ssz_deserialize_size` (text 8496 to 8916), each checked by the kernel.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i8496 : instrAt 8496 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff60#64)) := by decide +kernel
theorem i8500 : instrAt 8500 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i8504 : instrAt 8504 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i8508 : instrAt 8508 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i8512 : instrAt 8512 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i8516 : instrAt 8516 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i8520 : instrAt 8520 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i8524 : instrAt 8524 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8528 : instrAt 8528 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8532 : instrAt 8532 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8536 : instrAt 8536 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8540 : instrAt 8540 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8544 : instrAt 8544 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000028#64)) := by decide +kernel
theorem i8548 : instrAt 8548 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x14#5) 0x0048#16 0) := by decide +kernel
theorem i8552 : instrAt 8552 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x14#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x14#5) (Reg.gpr 0x09#5)) := by decide +kernel
theorem i8556 : instrAt 8556 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8560 : instrAt 8560 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000040#64)) := by decide +kernel
theorem i8564 : instrAt 8564 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8568 : instrAt 8568 = some (Instr.bCond (CondCode.CC) 0x0000000000000140#64) := by decide +kernel
theorem i8572 : instrAt 8572 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x17#5) 0x060#12 false) := by decide +kernel
theorem i8576 : instrAt 8576 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8580 : instrAt 8580 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8584 : instrAt 8584 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8588 : instrAt 8588 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8592 : instrAt 8592 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8596 : instrAt 8596 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8600 : instrAt 8600 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i8604 : instrAt 8604 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8608 : instrAt 8608 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x17#5) 0x008#12 false) := by decide +kernel
theorem i8612 : instrAt 8612 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000020#64)) := by decide +kernel
theorem i8616 : instrAt 8616 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0058#16 0) := by decide +kernel
theorem i8620 : instrAt 8620 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8624 : instrAt 8624 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0018#16 0) := by decide +kernel
theorem i8628 : instrAt 8628 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8632 : instrAt 8632 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0040#16 0) := by decide +kernel
theorem i8636 : instrAt 8636 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i8640 : instrAt 8640 = some (Instr.adr false (Reg.gpr 0x09#5) 0x00000000000003f0#64) := by decide +kernel
theorem i8644 : instrAt 8644 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i8648 : instrAt 8648 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x19#5) 0x0000#16 0) := by decide +kernel
theorem i8652 : instrAt 8652 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8656 : instrAt 8656 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x15#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8660 : instrAt 8660 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000010#64)) := by decide +kernel
theorem i8664 : instrAt 8664 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8668 : instrAt 8668 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8672 : instrAt 8672 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i8676 : instrAt 8676 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i8680 : instrAt 8680 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i8684 : instrAt 8684 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i8688 : instrAt 8688 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8692 : instrAt 8692 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8696 : instrAt 8696 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0c#5) 0x0000000000000060#64) := by decide +kernel
theorem i8700 : instrAt 8700 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i8704 : instrAt 8704 = some (Instr.bCond (CondCode.EQ) 0x0000000000000028#64) := by decide +kernel
theorem i8708 : instrAt 8708 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x007#12 false) := by decide +kernel
theorem i8712 : instrAt 8712 = some (Instr.bCond (CondCode.EQ) 0x0000000000000020#64) := by decide +kernel
theorem i8716 : instrAt 8716 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8720 : instrAt 8720 = some (Instr.bCond (CondCode.EQ) 0x0000000000000018#64) := by decide +kernel
theorem i8724 : instrAt 8724 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0005#16 0) := by decide +kernel
theorem i8728 : instrAt 8728 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x003#12 false) := by decide +kernel
theorem i8732 : instrAt 8732 = some (Instr.bCond (CondCode.NE) 0x000000000000008c#64) := by decide +kernel
theorem i8736 : instrAt 8736 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001c#16 0) := by decide +kernel
theorem i8740 : instrAt 8740 = some (Instr.b 0x0000000000000084#64) := by decide +kernel
theorem i8744 : instrAt 8744 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i8748 : instrAt 8748 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000020#64)) := by decide +kernel
theorem i8752 : instrAt 8752 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x19#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8756 : instrAt 8756 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i8760 : instrAt 8760 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8764 : instrAt 8764 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8768 : instrAt 8768 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i8772 : instrAt 8772 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i8776 : instrAt 8776 = some (Instr.bl 0xfffffffffffff6e8#64) := by decide +kernel
theorem i8780 : instrAt 8780 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x000000000000005c#64) := by decide +kernel
theorem i8784 : instrAt 8784 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000020#64)) := by decide +kernel
theorem i8788 : instrAt 8788 = some (Instr.b 0x000000000000003c#64) := by decide +kernel
theorem i8792 : instrAt 8792 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0d#5) 0x0002#16 0) := by decide +kernel
theorem i8796 : instrAt 8796 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i8800 : instrAt 8800 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8804 : instrAt 8804 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8808 : instrAt 8808 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i8812 : instrAt 8812 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i8816 : instrAt 8816 = some (Instr.bl 0xfffffffffffff6c0#64) := by decide +kernel
theorem i8820 : instrAt 8820 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000034#64) := by decide +kernel
theorem i8824 : instrAt 8824 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i8828 : instrAt 8828 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8832 : instrAt 8832 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x004#12 false) := by decide +kernel
theorem i8836 : instrAt 8836 = some (Instr.bCond (CondCode.EQ) 0x0000000000000020#64) := by decide +kernel
theorem i8840 : instrAt 8840 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x006#12 false) := by decide +kernel
theorem i8844 : instrAt 8844 = some (Instr.bCond (CondCode.EQ) 0x0000000000000018#64) := by decide +kernel
theorem i8848 : instrAt 8848 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i8852 : instrAt 8852 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8856 : instrAt 8856 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0d#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8860 : instrAt 8860 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0006#16 0) := by decide +kernel
theorem i8864 : instrAt 8864 = some (Instr.bCond (CondCode.NE) 0x0000000000000008#64) := by decide +kernel
theorem i8868 : instrAt 8868 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i8872 : instrAt 8872 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000014#64) := by decide +kernel
theorem i8876 : instrAt 8876 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8880 : instrAt 8880 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i8884 : instrAt 8884 = some (Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i8888 : instrAt 8888 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0001#16 0) := by decide +kernel
theorem i8892 : instrAt 8892 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i8896 : instrAt 8896 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i8900 : instrAt 8900 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i8904 : instrAt 8904 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i8908 : instrAt 8908 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i8912 : instrAt 8912 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i8916 : instrAt 8916 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

theorem enter_code : EnterCode 8496 160 where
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

theorem leave_code : LeaveCode 8892 160 where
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

end Ssz.ARM64.ssz_deserialize_size
