import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 3944 to 4227, each checked by the kernel
(regenerated 2026-12-10 from the final fixed image (carry zero copy, saturating index adds); no word is a relocation).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

theorem i3944 : instrAt 3944 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3948 : instrAt 3948 = some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000024#64) := by decide +kernel
theorem i3952 : instrAt 3952 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i3956 : instrAt 3956 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i3960 : instrAt 3960 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3964 : instrAt 3964 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3968 : instrAt 3968 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.sp) 0x080#12 false) := by decide +kernel
theorem i3972 : instrAt 3972 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i3976 : instrAt 3976 = some (Arm64.Instr.bl 0xfffffffffffff608#64) := by decide +kernel
theorem i3980 : instrAt 3980 = some (Arm64.Instr.b 0xffffffffffffff78#64) := by decide +kernel
theorem i3984 : instrAt 3984 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000028#64)) := by decide +kernel
theorem i3988 : instrAt 3988 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 5) := by decide +kernel
theorem i3992 : instrAt 3992 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3996 : instrAt 3996 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4000 : instrAt 4000 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4004 : instrAt 4004 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4008 : instrAt 4008 = some (Arm64.Instr.b 0xffffffffffffff5c#64) := by decide +kernel
theorem i4012 : instrAt 4012 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i4016 : instrAt 4016 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i4020 : instrAt 4020 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4024 : instrAt 4024 = some (Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000154#64) := by decide +kernel
theorem i4028 : instrAt 4028 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4032 : instrAt 4032 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0b#5) 0x00000000000001a8#64) := by decide +kernel
theorem i4036 : instrAt 4036 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i4040 : instrAt 4040 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i4044 : instrAt 4044 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4048 : instrAt 4048 = some (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSINV) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.xzr) (Arm64.CondCode.CC)) := by decide +kernel
theorem i4052 : instrAt 4052 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i4056 : instrAt 4056 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4060 : instrAt 4060 = some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000194#64) := by decide +kernel
theorem i4064 : instrAt 4064 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i4068 : instrAt 4068 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x1c#5) 0x008#12 false) := by decide +kernel
theorem i4072 : instrAt 4072 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4076 : instrAt 4076 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4080 : instrAt 4080 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.sp) 0x090#12 false) := by decide +kernel
theorem i4084 : instrAt 4084 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4088 : instrAt 4088 = some (Arm64.Instr.bl 0xfffffffffffff278#64) := by decide +kernel
theorem i4092 : instrAt 4092 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x00#5) 0x0000000000000180#64) := by decide +kernel
theorem i4096 : instrAt 4096 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x1c#5) 0x008#12 false) := by decide +kernel
theorem i4100 : instrAt 4100 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x14#5) 0x060#12 false) := by decide +kernel
theorem i4104 : instrAt 4104 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4108 : instrAt 4108 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 0x068#12 false) := by decide +kernel
theorem i4112 : instrAt 4112 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4116 : instrAt 4116 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4120 : instrAt 4120 = some (Arm64.Instr.b 0xfffffffffffffe1c#64) := by decide +kernel
theorem i4124 : instrAt 4124 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i4128 : instrAt 4128 = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c8#64)) := by decide +kernel
theorem i4132 : instrAt 4132 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4136 : instrAt 4136 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x09#5) 0x00000000000000e4#64) := by decide +kernel
theorem i4140 : instrAt 4140 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i4144 : instrAt 4144 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i4148 : instrAt 4148 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4152 : instrAt 4152 = some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000140#64) := by decide +kernel
theorem i4156 : instrAt 4156 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x001#12 false) := by decide +kernel
theorem i4160 : instrAt 4160 = some (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x09#5)) := by decide +kernel
theorem i4164 : instrAt 4164 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1b#5) 0x001#12 false) := by decide +kernel
theorem i4168 : instrAt 4168 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x00000000000000c8#64)) := by decide +kernel
theorem i4172 : instrAt 4172 = some (Arm64.Instr.tbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x0c#5) 0 0x0000000000000064#64) := by decide +kernel
theorem i4176 : instrAt 4176 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i4180 : instrAt 4180 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0e#5) 0x0000000000000050#64) := by decide +kernel
theorem i4184 : instrAt 4184 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel
theorem i4188 : instrAt 4188 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 5) := by decide +kernel
theorem i4192 : instrAt 4192 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x0c#5) 0x018#12 false) := by decide +kernel
theorem i4196 : instrAt 4196 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0d#5) 0x040#12 false) := by decide +kernel
theorem i4200 : instrAt 4200 = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000010#64) := by decide +kernel
theorem i4204 : instrAt 4204 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x0000000000000000#64)) := by decide +kernel
theorem i4208 : instrAt 4208 = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x0000000000000010#64)) := by decide +kernel
theorem i4212 : instrAt 4212 = some (Arm64.Instr.b 0x0000000000000030#64) := by decide +kernel
theorem i4216 : instrAt 4216 = some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 0) := by decide +kernel
theorem i4220 : instrAt 4220 = some (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSLV) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0d#5)) := by decide +kernel
theorem i4224 : instrAt 4224 = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) := by decide +kernel

end Ssz.ARM64.ssz_build_proof
