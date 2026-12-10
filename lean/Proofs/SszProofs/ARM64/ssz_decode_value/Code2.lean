import SszProofs.ARM64.ssz_decode_value.Code

/-!
The decoded words of `ssz_decode_value`, second part (7484 to 8492).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i7484 : instrAt 7484 = some (Instr.b 0x0000000000000330#64) := by decide +kernel
theorem i7488 : instrAt 7488 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x0d#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7492 : instrAt 7492 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0f#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i7496 : instrAt 7496 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0f#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7500 : instrAt 7500 = some (Instr.bCond (CondCode.NE) 0x000000000000039c#64) := by decide +kernel
theorem i7504 : instrAt 7504 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x1c#5)   (Reg.xzr)   (Reg.gpr 0x0d#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7508 : instrAt 7508 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i7512 : instrAt 7512 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x09#5)   (Reg.gpr 0x1c#5)   0x020#12   false) := by decide +kernel
theorem i7516 : instrAt 7516 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x09#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7520 : instrAt 7520 = some (Instr.bCond (CondCode.CS) 0x0000000000000024#64) := by decide +kernel
theorem i7524 : instrAt 7524 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7528 : instrAt 7528 = some (Instr.tbz (RegWidth.W32) true (Reg.gpr 0x0c#5) 0 0x000000000000000c#64) := by decide +kernel
theorem i7532 : instrAt 7532 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x09#5)   (Reg.gpr 0x09#5)   0x020#12   false) := by decide +kernel
theorem i7536 : instrAt 7536 = some (Instr.b 0xffffffffffffffec#64) := by decide +kernel
theorem i7540 : instrAt 7540 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7544 : instrAt 7544 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i7548 : instrAt 7548 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0a#5)   (AddrMode.RegOffset (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i7552 : instrAt 7552 = some (Instr.b 0x000000000000000c#64) := by decide +kernel
theorem i7556 : instrAt 7556 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x09#5) 0x0000#16 0) := by decide +kernel
theorem i7560 : instrAt 7560 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0a#5)   (Reg.xzr)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7564 : instrAt 7564 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7568 : instrAt 7568 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i7572 : instrAt 7572 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0f#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i7576 : instrAt 7576 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x0f#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7580 : instrAt 7580 = some (Instr.bCond (CondCode.CS) 0x000000000000000c#64) := by decide +kernel
theorem i7584 : instrAt 7584 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000360#64) := by decide +kernel
theorem i7588 : instrAt 7588 = some (Instr.b 0x0000000000000364#64) := by decide +kernel
theorem i7592 : instrAt 7592 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x000000000000000c#64) := by decide +kernel
theorem i7596 : instrAt 7596 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x1c#5)   (Reg.xzr)   (Reg.gpr 0x09#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7600 : instrAt 7600 = some (Instr.b 0xffffffffffffffa4#64) := by decide +kernel
theorem i7604 : instrAt 7604 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i7608 : instrAt 7608 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i7612 : instrAt 7612 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x09#5)   (Reg.gpr 0x1c#5)   0x020#12   false) := by decide +kernel
theorem i7616 : instrAt 7616 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x09#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7620 : instrAt 7620 = some (Instr.bCond (CondCode.CS) 0x0000000000000024#64) := by decide +kernel
theorem i7624 : instrAt 7624 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7628 : instrAt 7628 = some (Instr.tbz (RegWidth.W32) true (Reg.gpr 0x0c#5) 0 0x000000000000000c#64) := by decide +kernel
theorem i7632 : instrAt 7632 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x09#5)   (Reg.gpr 0x09#5)   0x020#12   false) := by decide +kernel
theorem i7636 : instrAt 7636 = some (Instr.b 0xffffffffffffffec#64) := by decide +kernel
theorem i7640 : instrAt 7640 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7644 : instrAt 7644 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i7648 : instrAt 7648 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0a#5)   (AddrMode.RegOffset (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i7652 : instrAt 7652 = some (Instr.b 0x000000000000000c#64) := by decide +kernel
theorem i7656 : instrAt 7656 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x09#5) 0x0000#16 0) := by decide +kernel
theorem i7660 : instrAt 7660 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0a#5)   (Reg.xzr)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7664 : instrAt 7664 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x09#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i7668 : instrAt 7668 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7672 : instrAt 7672 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i7676 : instrAt 7676 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0f#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i7680 : instrAt 7680 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x0f#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7684 : instrAt 7684 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7688 : instrAt 7688 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x16#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7692 : instrAt 7692 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7696 : instrAt 7696 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7700 : instrAt 7700 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i7704 : instrAt 7704 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MADD)   (Reg.gpr 0x18#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x11#5)   (Reg.gpr 0x10#5)) := by decide +kernel
theorem i7708 : instrAt 7708 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i7712 : instrAt 7712 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x16#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i7716 : instrAt 7716 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i7720 : instrAt 7720 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x11#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i7724 : instrAt 7724 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i7728 : instrAt 7728 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x00#5)   (Reg.xzr)   (Reg.gpr 0x13#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7732 : instrAt 7732 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x01#5)   (Reg.xzr)   (Reg.gpr 0x18#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7736 : instrAt 7736 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x02#5)   (Reg.sp)   0x060#12   false) := by decide +kernel
theorem i7740 : instrAt 7740 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x03#5)   (Reg.xzr)   (Reg.gpr 0x15#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7744 : instrAt 7744 = some (Instr.bl 0xfffffffffffffaf0#64) := by decide +kernel
theorem i7748 : instrAt 7748 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x00000000000002c8#64) := by decide +kernel
theorem i7752 : instrAt 7752 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i7756 : instrAt 7756 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x1c#5) 0xffffffffffffff6c#64) := by decide +kernel
theorem i7760 : instrAt 7760 = some (Instr.b 0x000000000000021c#64) := by decide +kernel
theorem i7764 : instrAt 7764 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7768 : instrAt 7768 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7772 : instrAt 7772 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i7776 : instrAt 7776 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MADD)   (Reg.gpr 0x1a#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x11#5)   (Reg.gpr 0x10#5)) := by decide +kernel
theorem i7780 : instrAt 7780 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7784 : instrAt 7784 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x00000000000000b0#64) := by decide +kernel
theorem i7788 : instrAt 7788 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x19#5) 0x0000000000000090#64) := by decide +kernel
theorem i7792 : instrAt 7792 = some (Instr.dataProc2   (RegWidth.W64)   (DataProc2Op.UDIV)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x19#5)   (Reg.gpr 0x0a#5)) := by decide +kernel
theorem i7796 : instrAt 7796 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MSUB)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x19#5)) := by decide +kernel
theorem i7800 : instrAt 7800 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0b#5) 0x0000000000000260#64) := by decide +kernel
theorem i7804 : instrAt 7804 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7808 : instrAt 7808 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7812 : instrAt 7812 = some (Instr.bCond (CondCode.HI) 0x0000000000000234#64) := by decide +kernel
theorem i7816 : instrAt 7816 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7820 : instrAt 7820 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7824 : instrAt 7824 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i7828 : instrAt 7828 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x17#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7832 : instrAt 7832 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7836 : instrAt 7836 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7840 : instrAt 7840 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000020#64)) := by decide +kernel
theorem i7844 : instrAt 7844 = some (Instr.dataProc3   (RegWidth.W64)   (DataProc3Op.MADD)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x1b#5)   (Reg.xzr)) := by decide +kernel
theorem i7848 : instrAt 7848 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0b#5)   0x007#12   false) := by decide +kernel
theorem i7852 : instrAt 7852 = some (Instr.logicalImm   (RegWidth.W64)   (LogicalOp.AND)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0b#5)   0xfffffffffffffff8#64) := by decide +kernel
theorem i7856 : instrAt 7856 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7860 : instrAt 7860 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7864 : instrAt 7864 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x1b#5) 0x00000000000001b4#64) := by decide +kernel
theorem i7868 : instrAt 7868 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7872 : instrAt 7872 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i7876 : instrAt 7876 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x17#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i7880 : instrAt 7880 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i7884 : instrAt 7884 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x11#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i7888 : instrAt 7888 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i7892 : instrAt 7892 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x00#5)   (Reg.xzr)   (Reg.gpr 0x13#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7896 : instrAt 7896 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x01#5)   (Reg.xzr)   (Reg.gpr 0x1a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7900 : instrAt 7900 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x02#5)   (Reg.sp)   0x060#12   false) := by decide +kernel
theorem i7904 : instrAt 7904 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x03#5)   (Reg.xzr)   (Reg.gpr 0x15#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7908 : instrAt 7908 = some (Instr.bl 0xfffffffffffffa4c#64) := by decide +kernel
theorem i7912 : instrAt 7912 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000224#64) := by decide +kernel
theorem i7916 : instrAt 7916 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000020#64)) := by decide +kernel
theorem i7920 : instrAt 7920 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7924 : instrAt 7924 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x1b#5)   0x001#12   false) := by decide +kernel
theorem i7928 : instrAt 7928 = some (Instr.b 0xffffffffffffffc0#64) := by decide +kernel
theorem i7932 : instrAt 7932 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7936 : instrAt 7936 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7940 : instrAt 7940 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i7944 : instrAt 7944 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x17#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7948 : instrAt 7948 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7952 : instrAt 7952 = some (Instr.str   (MemWidth.X64)   (Reg.xzr)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7956 : instrAt 7956 = some (Instr.b 0x0000000000000158#64) := by decide +kernel
theorem i7960 : instrAt 7960 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   0x007#12   false) := by decide +kernel
theorem i7964 : instrAt 7964 = some (Instr.bCond (CondCode.NE) 0x0000000000000038#64) := by decide +kernel
theorem i7968 : instrAt 7968 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7972 : instrAt 7972 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x19#5)   (ShiftType.LSR)   2) := by decide +kernel
theorem i7976 : instrAt 7976 = some (Instr.bCond (CondCode.HI) 0x00000000000001b8#64) := by decide +kernel
theorem i7980 : instrAt 7980 = some (Instr.bitfield   (RegWidth.W64)   (BitfieldOp.UBFM)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x1b#5)   62   61) := by decide +kernel
theorem i7984 : instrAt 7984 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7988 : instrAt 7988 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7992 : instrAt 7992 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i7996 : instrAt 7996 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8000 : instrAt 8000 = some (Instr.bCond (CondCode.CC) 0x0000000000000160#64) := by decide +kernel
theorem i8004 : instrAt 8004 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8008 : instrAt 8008 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8012 : instrAt 8012 = some (Instr.bCond (CondCode.NE) 0x000000000000019c#64) := by decide +kernel
theorem i8016 : instrAt 8016 = some (Instr.b 0x000000000000005c#64) := by decide +kernel
theorem i8020 : instrAt 8020 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x19#5) 0xffffffffffffffa8#64) := by decide +kernel
theorem i8024 : instrAt 8024 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x19#5)   0x004#12   false) := by decide +kernel
theorem i8028 : instrAt 8028 = some (Instr.bCond (CondCode.CC) 0x0000000000000184#64) := by decide +kernel
theorem i8032 : instrAt 8032 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8036 : instrAt 8036 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   0x004#12   false) := by decide +kernel
theorem i8040 : instrAt 8040 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0d#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8044 : instrAt 8044 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8048 : instrAt 8048 = some (Instr.bCond (CondCode.HI) 0x0000000000000130#64) := by decide +kernel
theorem i8052 : instrAt 8052 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0e#5)   (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8056 : instrAt 8056 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   0x004#12   false) := by decide +kernel
theorem i8060 : instrAt 8060 = some (Instr.bCond (CondCode.CC) 0x0000000000000174#64) := by decide +kernel
theorem i8064 : instrAt 8064 = some (Instr.logicalImm   (RegWidth.W64)   (LogicalOp.ANDS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   0x0000000000000003#64) := by decide +kernel
theorem i8068 : instrAt 8068 = some (Instr.bCond (CondCode.NE) 0x0000000000000174#64) := by decide +kernel
theorem i8072 : instrAt 8072 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8076 : instrAt 8076 = some (Instr.bCond (CondCode.HI) 0x0000000000000174#64) := by decide +kernel
theorem i8080 : instrAt 8080 = some (Instr.bitfield   (RegWidth.W64)   (BitfieldOp.UBFM)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0e#5)   2   63) := by decide +kernel
theorem i8084 : instrAt 8084 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8088 : instrAt 8088 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x1b#5)   (Reg.gpr 0x0a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8092 : instrAt 8092 = some (Instr.bCond (CondCode.HI) 0x000000000000011c#64) := by decide +kernel
theorem i8096 : instrAt 8096 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x0e#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8100 : instrAt 8100 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0d#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8104 : instrAt 8104 = some (Instr.bCond (CondCode.HI) 0x00000000000000f8#64) := by decide +kernel
theorem i8108 : instrAt 8108 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0000#16 0) := by decide +kernel
theorem i8112 : instrAt 8112 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0a#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8116 : instrAt 8116 = some (Instr.bCond (CondCode.CS) 0x0000000000000030#64) := by decide +kernel
theorem i8120 : instrAt 8120 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0c#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i8124 : instrAt 8124 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x0a#5)   0x001#12   false) := by decide +kernel
theorem i8128 : instrAt 8128 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8132 : instrAt 8132 = some (Instr.bCond (CondCode.CS) 0x0000000000000018#64) := by decide +kernel
theorem i8136 : instrAt 8136 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0e#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0d#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i8140 : instrAt 8140 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8144 : instrAt 8144 = some (Instr.bCond (CondCode.CC) 0x0000000000000138#64) := by decide +kernel
theorem i8148 : instrAt 8148 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0a#5)   (Reg.xzr)   (Reg.gpr 0x0d#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8152 : instrAt 8152 = some (Instr.b 0xffffffffffffffd8#64) := by decide +kernel
theorem i8156 : instrAt 8156 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x19#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8160 : instrAt 8160 = some (Instr.bCond (CondCode.CC) 0x0000000000000120#64) := by decide +kernel
theorem i8164 : instrAt 8164 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8168 : instrAt 8168 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i8172 : instrAt 8172 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i8176 : instrAt 8176 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x10#5)   (Reg.gpr 0x1c#5)   (Reg.gpr 0x17#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8180 : instrAt 8180 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x10#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8184 : instrAt 8184 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1b#5)   (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8188 : instrAt 8188 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   2) := by decide +kernel
theorem i8192 : instrAt 8192 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8196 : instrAt 8196 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i8200 : instrAt 8200 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x18#5) 0x0000#16 0) := by decide +kernel
theorem i8204 : instrAt 8204 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x18#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8208 : instrAt 8208 = some (Instr.bCond (CondCode.CS) 0x000000000000005c#64) := by decide +kernel
theorem i8212 : instrAt 8212 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i8216 : instrAt 8216 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0c#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x18#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i8220 : instrAt 8220 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x18#5)   0x001#12   false) := by decide +kernel
theorem i8224 : instrAt 8224 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x0e#5)   (Reg.xzr)   (Reg.gpr 0x19#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8228 : instrAt 8228 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x0d#5)   (Reg.gpr 0x1b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8232 : instrAt 8232 = some (Instr.bCond (CondCode.CS) 0x0000000000000008#64) := by decide +kernel
theorem i8236 : instrAt 8236 = some (Instr.ldr   (RegWidth.W32)   (MemWidth.W32)   false   (Reg.gpr 0x0e#5)   (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0d#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i8240 : instrAt 8240 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0f#5)   (Reg.gpr 0x0e#5)   (Reg.gpr 0x0c#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8244 : instrAt 8244 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8248 : instrAt 8248 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i8252 : instrAt 8252 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i8256 : instrAt 8256 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0001#16 0) := by decide +kernel
theorem i8260 : instrAt 8260 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x11#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i8264 : instrAt 8264 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0f#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i8268 : instrAt 8268 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x00#5)   (Reg.xzr)   (Reg.gpr 0x13#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8272 : instrAt 8272 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x01#5)   (Reg.xzr)   (Reg.gpr 0x1a#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8276 : instrAt 8276 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x02#5)   (Reg.sp)   0x060#12   false) := by decide +kernel
theorem i8280 : instrAt 8280 = some (Instr.logicalShift   (RegWidth.W64)   (LogicalOp.ORR)   (Reg.gpr 0x03#5)   (Reg.xzr)   (Reg.gpr 0x15#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8284 : instrAt 8284 = some (Instr.bl 0xfffffffffffff8d4#64) := by decide +kernel
theorem i8288 : instrAt 8288 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x00000000000000ac#64) := by decide +kernel
theorem i8292 : instrAt 8292 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.ADD)   (Reg.gpr 0x18#5)   (Reg.gpr 0x18#5)   0x001#12   false) := by decide +kernel
theorem i8296 : instrAt 8296 = some (Instr.b 0xffffffffffffffa4#64) := by decide +kernel
theorem i8300 : instrAt 8300 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x09#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i8304 : instrAt 8304 = some (Instr.addSubImm   (RegWidth.W64)   (AddSubOp.SUBS)   (Reg.xzr)   (Reg.gpr 0x09#5)   0x001#12   false) := by decide +kernel
theorem i8308 : instrAt 8308 = some (Instr.bCond (CondCode.NE) 0x000000000000001c#64) := by decide +kernel
theorem i8312 : instrAt 8312 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i8316 : instrAt 8316 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000014#64) := by decide +kernel
theorem i8320 : instrAt 8320 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0b#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i8324 : instrAt 8324 = some (Instr.ldr   (RegWidth.W64)   (MemWidth.X64)   false   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8328 : instrAt 8328 = some (Instr.addSubShift   (RegWidth.W64)   (AddSubOp.SUB)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0c#5)   (Reg.gpr 0x0b#5)   (ShiftType.LSL)   0) := by decide +kernel
theorem i8332 : instrAt 8332 = some (Instr.str   (MemWidth.X64)   (Reg.gpr 0x0c#5)   (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8336 : instrAt 8336 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i8340 : instrAt 8340 = some (Instr.b 0x0000000000000080#64) := by decide +kernel
theorem i8344 : instrAt 8344 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0002#16 0) := by decide +kernel
theorem i8348 : instrAt 8348 = some (Instr.b 0x0000000000000070#64) := by decide +kernel
theorem i8352 : instrAt 8352 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0005#16 0) := by decide +kernel
theorem i8356 : instrAt 8356 = some (Instr.b 0x0000000000000068#64) := by decide +kernel
theorem i8360 : instrAt 8360 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0010#16 0) := by decide +kernel
theorem i8364 : instrAt 8364 = some (Instr.b 0x0000000000000060#64) := by decide +kernel
theorem i8368 : instrAt 8368 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000f#16 0) := by decide +kernel
theorem i8372 : instrAt 8372 = some (Instr.b 0x0000000000000058#64) := by decide +kernel
theorem i8376 : instrAt 8376 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0011#16 0) := by decide +kernel
theorem i8380 : instrAt 8380 = some (Instr.b 0x0000000000000050#64) := by decide +kernel
theorem i8384 : instrAt 8384 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000c#16 0) := by decide +kernel
theorem i8388 : instrAt 8388 = some (Instr.b 0x0000000000000048#64) := by decide +kernel
theorem i8392 : instrAt 8392 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000d#16 0) := by decide +kernel
theorem i8396 : instrAt 8396 = some (Instr.b 0x0000000000000040#64) := by decide +kernel
theorem i8400 : instrAt 8400 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000e#16 0) := by decide +kernel
theorem i8404 : instrAt 8404 = some (Instr.b 0x0000000000000038#64) := by decide +kernel
theorem i8408 : instrAt 8408 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0004#16 0) := by decide +kernel
theorem i8412 : instrAt 8412 = some (Instr.b 0x0000000000000030#64) := by decide +kernel
theorem i8416 : instrAt 8416 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0003#16 0) := by decide +kernel
theorem i8420 : instrAt 8420 = some (Instr.b 0x0000000000000028#64) := by decide +kernel
theorem i8424 : instrAt 8424 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0007#16 0) := by decide +kernel
theorem i8428 : instrAt 8428 = some (Instr.b 0x0000000000000020#64) := by decide +kernel
theorem i8432 : instrAt 8432 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000b#16 0) := by decide +kernel
theorem i8436 : instrAt 8436 = some (Instr.b 0x0000000000000018#64) := by decide +kernel
theorem i8440 : instrAt 8440 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000a#16 0) := by decide +kernel
theorem i8444 : instrAt 8444 = some (Instr.b 0x0000000000000010#64) := by decide +kernel
theorem i8448 : instrAt 8448 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0009#16 0) := by decide +kernel
theorem i8452 : instrAt 8452 = some (Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i8456 : instrAt 8456 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0008#16 0) := by decide +kernel
theorem i8460 : instrAt 8460 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x09#5)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i8464 : instrAt 8464 = some (Instr.stp   (RegWidth.W64)   (Reg.gpr 0x09#5)   (Reg.gpr 0x0a#5)   (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8468 : instrAt 8468 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x1b#5)   (Reg.gpr 0x1c#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i8472 : instrAt 8472 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x19#5)   (Reg.gpr 0x1a#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i8476 : instrAt 8476 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x17#5)   (Reg.gpr 0x18#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i8480 : instrAt 8480 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x15#5)   (Reg.gpr 0x16#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i8484 : instrAt 8484 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x13#5)   (Reg.gpr 0x14#5)   (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i8488 : instrAt 8488 = some (Instr.ldp   (RegWidth.W64)   false   (Reg.gpr 0x1d#5)   (Reg.gpr 0x1e#5)   (AddrMode.PostIndex (Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i8492 : instrAt 8492 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

end Ssz.ARM64.ssz_decode_value
