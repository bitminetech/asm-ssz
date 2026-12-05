import SszProofs.ARM64.ssz_deserialize_size.QStepX

/-!
The decoded words of `ssz_deserialize` (text 7680 to 8392), each checked by the kernel.
-/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i7684 : instrAt 7684 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i7688 : instrAt 7688 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i7692 : instrAt 7692 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i7696 : instrAt 7696 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i7700 : instrAt 7700 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i7704 : instrAt 7704 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i7708 : instrAt 7708 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7712 : instrAt 7712 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7716 : instrAt 7716 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7720 : instrAt 7720 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7724 : instrAt 7724 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7728 : instrAt 7728 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000028#64)) := by decide +kernel
theorem i7732 : instrAt 7732 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x14#5) 0x0048#16 0) := by decide +kernel
theorem i7736 : instrAt 7736 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x14#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x14#5) (Reg.gpr 0x09#5)) := by decide +kernel
theorem i7740 : instrAt 7740 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7744 : instrAt 7744 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000040#64)) := by decide +kernel
theorem i7748 : instrAt 7748 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7752 : instrAt 7752 = some (Instr.bCond (CondCode.CC) 0x0000000000000264#64) := by decide +kernel
theorem i7756 : instrAt 7756 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x17#5) 0x060#12 false) := by decide +kernel
theorem i7760 : instrAt 7760 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7764 : instrAt 7764 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7768 : instrAt 7768 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7772 : instrAt 7772 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7776 : instrAt 7776 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x00#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7780 : instrAt 7780 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7784 : instrAt 7784 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7788 : instrAt 7788 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7792 : instrAt 7792 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x17#5) 0x008#12 false) := by decide +kernel
theorem i7796 : instrAt 7796 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000020#64)) := by decide +kernel
theorem i7800 : instrAt 7800 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0058#16 0) := by decide +kernel
theorem i7804 : instrAt 7804 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7808 : instrAt 7808 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0018#16 0) := by decide +kernel
theorem i7812 : instrAt 7812 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7816 : instrAt 7816 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0040#16 0) := by decide +kernel
theorem i7820 : instrAt 7820 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7824 : instrAt 7824 = some (Instr.adr false (Reg.gpr 0x09#5) 0x0000000000000240#64) := by decide +kernel
theorem i7828 : instrAt 7828 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i7832 : instrAt 7832 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x19#5) 0x0000#16 0) := by decide +kernel
theorem i7836 : instrAt 7836 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i7840 : instrAt 7840 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x15#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7844 : instrAt 7844 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000010#64)) := by decide +kernel
theorem i7848 : instrAt 7848 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7852 : instrAt 7852 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7856 : instrAt 7856 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i7860 : instrAt 7860 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i7864 : instrAt 7864 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i7868 : instrAt 7868 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i7872 : instrAt 7872 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i7876 : instrAt 7876 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i7880 : instrAt 7880 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0c#5) 0x0000000000000060#64) := by decide +kernel
theorem i7884 : instrAt 7884 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i7888 : instrAt 7888 = some (Instr.bCond (CondCode.EQ) 0x0000000000000028#64) := by decide +kernel
theorem i7892 : instrAt 7892 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x007#12 false) := by decide +kernel
theorem i7896 : instrAt 7896 = some (Instr.bCond (CondCode.EQ) 0x0000000000000020#64) := by decide +kernel
theorem i7900 : instrAt 7900 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7904 : instrAt 7904 = some (Instr.bCond (CondCode.EQ) 0x0000000000000018#64) := by decide +kernel
theorem i7908 : instrAt 7908 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0005#16 0) := by decide +kernel
theorem i7912 : instrAt 7912 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x003#12 false) := by decide +kernel
theorem i7916 : instrAt 7916 = some (Instr.bCond (CondCode.NE) 0x000000000000008c#64) := by decide +kernel
theorem i7920 : instrAt 7920 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001c#16 0) := by decide +kernel
theorem i7924 : instrAt 7924 = some (Instr.b 0x0000000000000084#64) := by decide +kernel
theorem i7928 : instrAt 7928 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i7932 : instrAt 7932 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000020#64)) := by decide +kernel
theorem i7936 : instrAt 7936 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x19#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7940 : instrAt 7940 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i7944 : instrAt 7944 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7948 : instrAt 7948 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7952 : instrAt 7952 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i7956 : instrAt 7956 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i7960 : instrAt 7960 = some (Instr.bl 0xfffffffffffff538#64) := by decide +kernel
theorem i7964 : instrAt 7964 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x000000000000005c#64) := by decide +kernel
theorem i7968 : instrAt 7968 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000020#64)) := by decide +kernel
theorem i7972 : instrAt 7972 = some (Instr.b 0x000000000000003c#64) := by decide +kernel
theorem i7976 : instrAt 7976 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0d#5) 0x0002#16 0) := by decide +kernel
theorem i7980 : instrAt 7980 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i7984 : instrAt 7984 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7988 : instrAt 7988 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i7992 : instrAt 7992 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i7996 : instrAt 7996 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i8000 : instrAt 8000 = some (Instr.bl 0xfffffffffffff510#64) := by decide +kernel
theorem i8004 : instrAt 8004 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000034#64) := by decide +kernel
theorem i8008 : instrAt 8008 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i8012 : instrAt 8012 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8016 : instrAt 8016 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x004#12 false) := by decide +kernel
theorem i8020 : instrAt 8020 = some (Instr.bCond (CondCode.EQ) 0x0000000000000020#64) := by decide +kernel
theorem i8024 : instrAt 8024 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x006#12 false) := by decide +kernel
theorem i8028 : instrAt 8028 = some (Instr.bCond (CondCode.EQ) 0x0000000000000018#64) := by decide +kernel
theorem i8032 : instrAt 8032 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i8036 : instrAt 8036 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8040 : instrAt 8040 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0d#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8044 : instrAt 8044 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0006#16 0) := by decide +kernel
theorem i8048 : instrAt 8048 = some (Instr.bCond (CondCode.NE) 0x0000000000000008#64) := by decide +kernel
theorem i8052 : instrAt 8052 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i8056 : instrAt 8056 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000138#64) := by decide +kernel
theorem i8060 : instrAt 8060 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8064 : instrAt 8064 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0b#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8068 : instrAt 8068 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x09#5) 0x0000000000000014#64) := by decide +kernel
theorem i8072 : instrAt 8072 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8076 : instrAt 8076 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8080 : instrAt 8080 = some (Instr.bCond (CondCode.CC) 0x000000000000011c#64) := by decide +kernel
theorem i8084 : instrAt 8084 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x16#5) 0x008#12 false) := by decide +kernel
theorem i8088 : instrAt 8088 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x16#5) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8092 : instrAt 8092 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8096 : instrAt 8096 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0d#5) 0x008#12 false) := by decide +kernel
theorem i8100 : instrAt 8100 = some (Instr.bCond (CondCode.CC) 0x000000000000000c#64) := by decide +kernel
theorem i8104 : instrAt 8104 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.PostIndex (Reg.gpr 0x0b#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8108 : instrAt 8108 = some (Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i8112 : instrAt 8112 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0b#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8116 : instrAt 8116 = some (Instr.bCond (CondCode.CS) 0x000000000000000c#64) := by decide +kernel
theorem i8120 : instrAt 8120 = some (Instr.str (MemWidth.B8) (Reg.xzr) (AddrMode.PostIndex (Reg.gpr 0x0b#5) 0x0000000000000001#64)) := by decide +kernel
theorem i8124 : instrAt 8124 = some (Instr.b 0xfffffffffffffff4#64) := by decide +kernel
theorem i8128 : instrAt 8128 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0001#16 0) := by decide +kernel
theorem i8132 : instrAt 8132 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i8136 : instrAt 8136 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x19#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8140 : instrAt 8140 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i8144 : instrAt 8144 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x15#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8148 : instrAt 8148 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000010#64)) := by decide +kernel
theorem i8152 : instrAt 8152 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8156 : instrAt 8156 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8160 : instrAt 8160 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i8164 : instrAt 8164 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i8168 : instrAt 8168 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i8172 : instrAt 8172 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i8176 : instrAt 8176 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i8180 : instrAt 8180 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8184 : instrAt 8184 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0c#5) 0x0000000000000060#64) := by decide +kernel
theorem i8188 : instrAt 8188 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x009#12 false) := by decide +kernel
theorem i8192 : instrAt 8192 = some (Instr.bCond (CondCode.EQ) 0x0000000000000028#64) := by decide +kernel
theorem i8196 : instrAt 8196 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x007#12 false) := by decide +kernel
theorem i8200 : instrAt 8200 = some (Instr.bCond (CondCode.EQ) 0x0000000000000020#64) := by decide +kernel
theorem i8204 : instrAt 8204 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8208 : instrAt 8208 = some (Instr.bCond (CondCode.EQ) 0x0000000000000018#64) := by decide +kernel
theorem i8212 : instrAt 8212 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0005#16 0) := by decide +kernel
theorem i8216 : instrAt 8216 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x003#12 false) := by decide +kernel
theorem i8220 : instrAt 8220 = some (Instr.bCond (CondCode.NE) 0x000000000000008c#64) := by decide +kernel
theorem i8224 : instrAt 8224 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x001c#16 0) := by decide +kernel
theorem i8228 : instrAt 8228 = some (Instr.b 0x0000000000000084#64) := by decide +kernel
theorem i8232 : instrAt 8232 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i8236 : instrAt 8236 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000020#64)) := by decide +kernel
theorem i8240 : instrAt 8240 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x19#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8244 : instrAt 8244 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i8248 : instrAt 8248 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8252 : instrAt 8252 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8256 : instrAt 8256 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i8260 : instrAt 8260 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i8264 : instrAt 8264 = some (Instr.bl 0xfffffffffffff408#64) := by decide +kernel
theorem i8268 : instrAt 8268 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x000000000000005c#64) := by decide +kernel
theorem i8272 : instrAt 8272 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000020#64)) := by decide +kernel
theorem i8276 : instrAt 8276 = some (Instr.b 0x000000000000003c#64) := by decide +kernel
theorem i8280 : instrAt 8280 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0d#5) 0x0002#16 0) := by decide +kernel
theorem i8284 : instrAt 8284 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i8288 : instrAt 8288 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8292 : instrAt 8292 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8296 : instrAt 8296 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i8300 : instrAt 8300 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i8304 : instrAt 8304 = some (Instr.bl 0xfffffffffffff3e0#64) := by decide +kernel
theorem i8308 : instrAt 8308 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000034#64) := by decide +kernel
theorem i8312 : instrAt 8312 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i8316 : instrAt 8316 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8320 : instrAt 8320 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x004#12 false) := by decide +kernel
theorem i8324 : instrAt 8324 = some (Instr.bCond (CondCode.EQ) 0x0000000000000020#64) := by decide +kernel
theorem i8328 : instrAt 8328 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x006#12 false) := by decide +kernel
theorem i8332 : instrAt 8332 = some (Instr.bCond (CondCode.EQ) 0x0000000000000018#64) := by decide +kernel
theorem i8336 : instrAt 8336 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i8340 : instrAt 8340 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i8344 : instrAt 8344 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0d#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i8348 : instrAt 8348 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0006#16 0) := by decide +kernel
theorem i8352 : instrAt 8352 = some (Instr.bCond (CondCode.NE) 0x0000000000000008#64) := by decide +kernel
theorem i8356 : instrAt 8356 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i8360 : instrAt 8360 = some (Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i8364 : instrAt 8364 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0001#16 0) := by decide +kernel
theorem i8368 : instrAt 8368 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i8372 : instrAt 8372 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i8376 : instrAt 8376 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i8380 : instrAt 8380 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i8384 : instrAt 8384 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i8388 : instrAt 8388 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i8392 : instrAt 8392 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

theorem enter_code : EnterCode 7680 160 where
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

theorem leave_code : LeaveCode 8368 160 where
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

end Ssz.ARM64.ssz_deserialize
