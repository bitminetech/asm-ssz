import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 2920 to 3128 (labels 36 to 70), each checked
by the kernel.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i2920 : instrAt 2920 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000070#64) := by decide +kernel
theorem i2924 : instrAt 2924 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2928 : instrAt 2928 = some (Arm64.Instr.bCond (CondCode.CS) 0x0000000000000068#64) := by decide +kernel
theorem i2932 : instrAt 2932 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0x001#12 false) := by decide +kernel
theorem i2936 : instrAt 2936 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i2940 : instrAt 2940 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2944 : instrAt 2944 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSRV) (Reg.gpr 0x0c#5) (Reg.gpr 0x18#5) (Reg.gpr 0x0c#5)) := by decide +kernel
theorem i2948 : instrAt 2948 = some (Arm64.Instr.logicalImm (RegWidth.W64) (LogicalOp.AND) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 0x0000000000000001#64) := by decide +kernel
theorem i2952 : instrAt 2952 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i2956 : instrAt 2956 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 1) := by decide +kernel
theorem i2960 : instrAt 2960 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i2964 : instrAt 2964 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) 0x001#12 false) := by decide +kernel
theorem i2968 : instrAt 2968 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i2972 : instrAt 2972 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0e#5) 0xffffffffffffffbc#64) := by decide +kernel
theorem i2976 : instrAt 2976 = some (Arm64.Instr.logicalImm (RegWidth.W64) (LogicalOp.EOR) (Reg.gpr 0x0f#5) (Reg.gpr 0x0d#5) 0x0000000000000001#64) := by decide +kernel
theorem i2980 : instrAt 2980 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2984 : instrAt 2984 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSLV) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i2988 : instrAt 2988 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0f#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i2992 : instrAt 2992 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i2996 : instrAt 2996 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3000 : instrAt 3000 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i3004 : instrAt 3004 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x04#5) (Reg.gpr 0x0c#5) 0x018#12 false) := by decide +kernel
theorem i3008 : instrAt 3008 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3012 : instrAt 3012 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3016 : instrAt 3016 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i3020 : instrAt 3020 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3024 : instrAt 3024 = some (Arm64.Instr.bl 0xfffffffffffff8f0#64) := by decide +kernel
theorem i3028 : instrAt 3028 = some (Arm64.Instr.b 0xffffffffffffff84#64) := by decide +kernel
theorem i3032 : instrAt 3032 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i3036 : instrAt 3036 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i3040 : instrAt 3040 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3044 : instrAt 3044 = some (Arm64.Instr.bCond (CondCode.LS) 0x0000000000000054#64) := by decide +kernel
theorem i3048 : instrAt 3048 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3052 : instrAt 3052 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0b#5) 0x00000000000000a8#64) := by decide +kernel
theorem i3056 : instrAt 3056 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i3060 : instrAt 3060 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3064 : instrAt 3064 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3068 : instrAt 3068 = some (Arm64.Instr.bCond (CondCode.CS) 0x00000000000000a0#64) := by decide +kernel
theorem i3072 : instrAt 3072 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i3076 : instrAt 3076 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x1c#5) 0x008#12 false) := by decide +kernel
theorem i3080 : instrAt 3080 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3084 : instrAt 3084 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3088 : instrAt 3088 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x090#12 false) := by decide +kernel
theorem i3092 : instrAt 3092 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3096 : instrAt 3096 = some (Arm64.Instr.bl 0xfffffffffffff608#64) := by decide +kernel
theorem i3100 : instrAt 3100 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x14#5) (Reg.gpr 0x1c#5) 0x008#12 false) := by decide +kernel
theorem i3104 : instrAt 3104 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x14#5) 0x060#12 false) := by decide +kernel
theorem i3108 : instrAt 3108 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3112 : instrAt 3112 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 0x068#12 false) := by decide +kernel
theorem i3116 : instrAt 3116 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3120 : instrAt 3120 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1c#5) (Reg.xzr) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3124 : instrAt 3124 = some (Arm64.Instr.b 0xfffffffffffffe90#64) := by decide +kernel
theorem i3128 : instrAt 3128 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel

end Ssz.ARM64.ssz_build_proof
