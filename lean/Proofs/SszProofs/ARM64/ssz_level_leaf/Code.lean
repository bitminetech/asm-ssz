import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_level_leaf` (text 832 to 1044), each checked by the kernel.
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i832 : instrAt 832 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffffa0#64)) := by decide +kernel
theorem i836 : instrAt 836 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false) := by decide +kernel
theorem i840 : instrAt 840 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i844 : instrAt 844 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i848 : instrAt 848 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i852 : instrAt 852 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i856 : instrAt 856 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i860 : instrAt 860 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i864 : instrAt 864 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x14#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i868 : instrAt 868 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x15#5) (Reg.xzr) (Reg.gpr 0x02#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i872 : instrAt 872 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x16#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i876 : instrAt 876 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x04#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i880 : instrAt 880 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i884 : instrAt 884 = some (Arm64.Instr.cbz (RegWidth.W64) true (Reg.gpr 0x09#5) 0x0000000000000048#64) := by decide +kernel
theorem i888 : instrAt 888 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.xzr) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i892 : instrAt 892 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.xzr) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000010#64)) := by decide +kernel
theorem i896 : instrAt 896 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i900 : instrAt 900 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000018#64)) := by decide +kernel
theorem i904 : instrAt 904 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i908 : instrAt 908 = some (Arm64.Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 59 58) := by decide +kernel
theorem i912 : instrAt 912 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i916 : instrAt 916 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0d#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i920 : instrAt 920 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0e#5) 0x0020#16 0) := by decide +kernel
theorem i924 : instrAt 924 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0d#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i928 : instrAt 928 = some (Arm64.Instr.condSelect (RegWidth.W64) (CondSelectOp.CSEL) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x0e#5) (CondCode.CC)) := by decide +kernel
theorem i932 : instrAt 932 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0f#5) (Reg.xzr) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i936 : instrAt 936 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0d#5) 0x0000000000000050#64) := by decide +kernel
theorem i940 : instrAt 940 = some (Arm64.Instr.ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x10#5) (AddrMode.PostIndex (Reg.gpr 0x0a#5) 0x0000000000000001#64)) := by decide +kernel
theorem i944 : instrAt 944 = some (Arm64.Instr.str (MemWidth.B8) (Reg.gpr 0x10#5) (AddrMode.PostIndex (Reg.gpr 0x0f#5) 0x0000000000000001#64)) := by decide +kernel
theorem i948 : instrAt 948 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) 0x001#12 false) := by decide +kernel
theorem i952 : instrAt 952 = some (Arm64.Instr.b 0xfffffffffffffff0#64) := by decide +kernel
theorem i956 : instrAt 956 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x16#5) 0x008#12 false) := by decide +kernel
theorem i960 : instrAt 960 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i964 : instrAt 964 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i968 : instrAt 968 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i972 : instrAt 972 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x18#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i976 : instrAt 976 = some (Arm64.Instr.bl 0xfffffffffffffe50#64) := by decide +kernel
theorem i980 : instrAt 980 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x19#5) (Reg.gpr 0x18#5) 0x060#12 false) := by decide +kernel
theorem i984 : instrAt 984 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i988 : instrAt 988 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x068#12 false) := by decide +kernel
theorem i992 : instrAt 992 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x19#5) 0x0000000000000000#64)) := by decide +kernel
theorem i996 : instrAt 996 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1000 : instrAt 1000 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x18#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1004 : instrAt 1004 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1008 : instrAt 1008 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i1012 : instrAt 1012 = some (Arm64.Instr.bl 0x000000000000002c#64) := by decide +kernel
theorem i1016 : instrAt 1016 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i1020 : instrAt 1020 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i1024 : instrAt 1024 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i1028 : instrAt 1028 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i1032 : instrAt 1032 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i1036 : instrAt 1036 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i1040 : instrAt 1040 = some (Arm64.Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i1044 : instrAt 1044 = some (Arm64.Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

theorem enter_code : EnterCode 832 96 where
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

theorem leave_code : LeaveCode 1020 96 where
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


end Ssz.ARM64.ssz_level_leaf
