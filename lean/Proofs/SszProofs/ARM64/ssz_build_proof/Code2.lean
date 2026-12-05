import SszProofs.ARM64.ssz_hash_tree_root.HPlain
import SszProofs.ARM64.MerkleRecStep

/-!
The decoded words of `ssz_build_proof`, text 2696 to 2916 (labels 30 to 36), each checked
by the kernel.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i2696 : instrAt 2696 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) 0x000#12 false) := by decide +kernel
theorem i2700 : instrAt 2700 = some (Arm64.Instr.condSelect (RegWidth.W64) (CondSelectOp.CSINC) (Reg.gpr 0x0b#5) (Reg.xzr) (Reg.xzr) (CondCode.NE)) := by decide +kernel
theorem i2704 : instrAt 2704 = some (Arm64.Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 63 62) := by decide +kernel
theorem i2708 : instrAt 2708 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i2712 : instrAt 2712 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x14#5) (Reg.gpr 0x17#5) 0x0a0#12 false) := by decide +kernel
theorem i2716 : instrAt 2716 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2720 : instrAt 2720 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2724 : instrAt 2724 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i2728 : instrAt 2728 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2732 : instrAt 2732 = some (Arm64.Instr.bl 0xfffffffffffff5d4#64) := by decide +kernel
theorem i2736 : instrAt 2736 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x17#5) 0x100#12 false) := by decide +kernel
theorem i2740 : instrAt 2740 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x17#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2744 : instrAt 2744 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x100#12 false) := by decide +kernel
theorem i2748 : instrAt 2748 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2752 : instrAt 2752 = some (Arm64.Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x1b#5) 0x0000#16 0) := by decide +kernel
theorem i2756 : instrAt 2756 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2760 : instrAt 2760 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000170#64) := by decide +kernel
theorem i2764 : instrAt 2764 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000030#64)) := by decide +kernel
theorem i2768 : instrAt 2768 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000070#64) := by decide +kernel
theorem i2772 : instrAt 2772 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x001#12 false) := by decide +kernel
theorem i2776 : instrAt 2776 = some (Arm64.Instr.dataProc2 (RegWidth.W64) (DataProc2Op.LSRV) (Reg.gpr 0x0b#5) (Reg.gpr 0x18#5) (Reg.gpr 0x09#5)) := by decide +kernel
theorem i2780 : instrAt 2780 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) 0x001#12 false) := by decide +kernel
theorem i2784 : instrAt 2784 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2788 : instrAt 2788 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 5) := by decide +kernel
theorem i2792 : instrAt 2792 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 0x018#12 false) := by decide +kernel
theorem i2796 : instrAt 2796 = some (Arm64.Instr.tbz (RegWidth.W32) true (Reg.gpr 0x0b#5) 0 0x0000000000000020#64) := by decide +kernel
theorem i2800 : instrAt 2800 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i2804 : instrAt 2804 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0d#5) 0x000000000000004c#64) := by decide +kernel
theorem i2808 : instrAt 2808 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000038#64)) := by decide +kernel
theorem i2812 : instrAt 2812 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x0c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2816 : instrAt 2816 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x0c#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2820 : instrAt 2820 = some (Arm64.Instr.stp (RegWidth.W64) (Reg.xzr) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x0c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2824 : instrAt 2824 = some (Arm64.Instr.b 0x0000000000000038#64) := by decide +kernel
theorem i2828 : instrAt 2828 = some (Arm64.Instr.cbz (RegWidth.W64) true (Reg.gpr 0x09#5) 0x0000000000000180#64) := by decide +kernel
theorem i2832 : instrAt 2832 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i2836 : instrAt 2836 = some (Arm64.Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0d#5) 0x0000000000000124#64) := by decide +kernel
theorem i2840 : instrAt 2840 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i2844 : instrAt 2844 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000028#64)) := by decide +kernel
theorem i2848 : instrAt 2848 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.sp) 0x0000000000000088#64)) := by decide +kernel
theorem i2852 : instrAt 2852 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2856 : instrAt 2856 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x14#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2860 : instrAt 2860 = some (Arm64.Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x080#12 false) := by decide +kernel
theorem i2864 : instrAt 2864 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2868 : instrAt 2868 = some (Arm64.Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x04#5) (Reg.xzr) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2872 : instrAt 2872 = some (Arm64.Instr.bl 0xfffffffffffff988#64) := by decide +kernel
theorem i2876 : instrAt 2876 = some (Arm64.Instr.b 0x00000000000000fc#64) := by decide +kernel
theorem i2880 : instrAt 2880 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x09#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2884 : instrAt 2884 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i2888 : instrAt 2888 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000028#64)) := by decide +kernel
theorem i2892 : instrAt 2892 = some (Arm64.Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i2896 : instrAt 2896 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i2900 : instrAt 2900 = some (Arm64.Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i2904 : instrAt 2904 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i2908 : instrAt 2908 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i2912 : instrAt 2912 = some (Arm64.Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i2916 : instrAt 2916 = some (Arm64.Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0b#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel

end Ssz.ARM64.ssz_build_proof
