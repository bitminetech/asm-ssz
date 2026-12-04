import SszProofs.ARM64.ssz_decode_value.Code

/-!
The decoded words of `ssz_decode_value`, second part (2528 to 3536).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64

set_option maxRecDepth 100000

theorem i2528 : instrAt 2528 = some (Instr.b 0x0000000000000330#64) := by decide +kernel
theorem i2532 : instrAt 2532 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x0d#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2536 : instrAt 2536 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0f#5) (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i2540 : instrAt 2540 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0f#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2544 : instrAt 2544 = some (Instr.bCond (CondCode.NE) 0x000000000000039c#64) := by decide +kernel
theorem i2548 : instrAt 2548 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1c#5) (Reg.xzr) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2552 : instrAt 2552 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i2556 : instrAt 2556 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x1c#5) 0x020#12 false) := by decide +kernel
theorem i2560 : instrAt 2560 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2564 : instrAt 2564 = some (Instr.bCond (CondCode.CS) 0x0000000000000024#64) := by decide +kernel
theorem i2568 : instrAt 2568 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000018#64)) := by decide +kernel
theorem i2572 : instrAt 2572 = some (Instr.tbz (RegWidth.W32) true (Reg.gpr 0x0c#5) 0 0x000000000000000c#64) := by decide +kernel
theorem i2576 : instrAt 2576 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x020#12 false) := by decide +kernel
theorem i2580 : instrAt 2580 = some (Instr.b 0xffffffffffffffec#64) := by decide +kernel
theorem i2584 : instrAt 2584 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2588 : instrAt 2588 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i2592 : instrAt 2592 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0a#5) (AddrMode.RegOffset (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i2596 : instrAt 2596 = some (Instr.b 0x000000000000000c#64) := by decide +kernel
theorem i2600 : instrAt 2600 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x09#5) 0x0000#16 0) := by decide +kernel
theorem i2604 : instrAt 2604 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0a#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2608 : instrAt 2608 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2612 : instrAt 2612 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i2616 : instrAt 2616 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0f#5) (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i2620 : instrAt 2620 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2624 : instrAt 2624 = some (Instr.bCond (CondCode.CS) 0x000000000000000c#64) := by decide +kernel
theorem i2628 : instrAt 2628 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x0000000000000360#64) := by decide +kernel
theorem i2632 : instrAt 2632 = some (Instr.b 0x0000000000000364#64) := by decide +kernel
theorem i2636 : instrAt 2636 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x09#5) 0x000000000000000c#64) := by decide +kernel
theorem i2640 : instrAt 2640 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1c#5) (Reg.xzr) (Reg.gpr 0x09#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2644 : instrAt 2644 = some (Instr.b 0xffffffffffffffa4#64) := by decide +kernel
theorem i2648 : instrAt 2648 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b0#64)) := by decide +kernel
theorem i2652 : instrAt 2652 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000b8#64)) := by decide +kernel
theorem i2656 : instrAt 2656 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x1c#5) 0x020#12 false) := by decide +kernel
theorem i2660 : instrAt 2660 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2664 : instrAt 2664 = some (Instr.bCond (CondCode.CS) 0x0000000000000024#64) := by decide +kernel
theorem i2668 : instrAt 2668 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000018#64)) := by decide +kernel
theorem i2672 : instrAt 2672 = some (Instr.tbz (RegWidth.W32) true (Reg.gpr 0x0c#5) 0 0x000000000000000c#64) := by decide +kernel
theorem i2676 : instrAt 2676 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 0x020#12 false) := by decide +kernel
theorem i2680 : instrAt 2680 = some (Instr.b 0xffffffffffffffec#64) := by decide +kernel
theorem i2684 : instrAt 2684 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x09#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2688 : instrAt 2688 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i2692 : instrAt 2692 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0a#5) (AddrMode.RegOffset (Reg.gpr 0x0d#5) (Reg.gpr 0x0c#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i2696 : instrAt 2696 = some (Instr.b 0x000000000000000c#64) := by decide +kernel
theorem i2700 : instrAt 2700 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x09#5) 0x0000#16 0) := by decide +kernel
theorem i2704 : instrAt 2704 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0a#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2708 : instrAt 2708 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i2712 : instrAt 2712 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2716 : instrAt 2716 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i2720 : instrAt 2720 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0f#5) (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ExtendType.UXTX) 0)) := by decide +kernel
theorem i2724 : instrAt 2724 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2728 : instrAt 2728 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2732 : instrAt 2732 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0a#5) (Reg.gpr 0x16#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2736 : instrAt 2736 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x1c#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2740 : instrAt 2740 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2744 : instrAt 2744 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i2748 : instrAt 2748 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x18#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i2752 : instrAt 2752 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i2756 : instrAt 2756 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i2760 : instrAt 2760 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i2764 : instrAt 2764 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i2768 : instrAt 2768 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i2772 : instrAt 2772 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2776 : instrAt 2776 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x18#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2780 : instrAt 2780 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i2784 : instrAt 2784 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2788 : instrAt 2788 = some (Instr.bl 0xfffffffffffffafc#64) := by decide +kernel
theorem i2792 : instrAt 2792 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x00000000000002c8#64) := by decide +kernel
theorem i2796 : instrAt 2796 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a0#64)) := by decide +kernel
theorem i2800 : instrAt 2800 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x1c#5) 0xffffffffffffff6c#64) := by decide +kernel
theorem i2804 : instrAt 2804 = some (Instr.b 0x000000000000021c#64) := by decide +kernel
theorem i2808 : instrAt 2808 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2812 : instrAt 2812 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2816 : instrAt 2816 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0048#16 0) := by decide +kernel
theorem i2820 : instrAt 2820 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x11#5) (Reg.gpr 0x10#5)) := by decide +kernel
theorem i2824 : instrAt 2824 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000018#64)) := by decide +kernel
theorem i2828 : instrAt 2828 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x00000000000000b0#64) := by decide +kernel
theorem i2832 : instrAt 2832 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x19#5) 0x0000000000000090#64) := by decide +kernel
theorem i2836 : instrAt 2836 = some (Instr.dataProc2 (RegWidth.W64) (DataProc2Op.UDIV) (Reg.gpr 0x1b#5) (Reg.gpr 0x19#5) (Reg.gpr 0x0a#5)) := by decide +kernel
theorem i2840 : instrAt 2840 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MSUB) (Reg.gpr 0x0b#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x19#5)) := by decide +kernel
theorem i2844 : instrAt 2844 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x0b#5) 0x0000000000000260#64) := by decide +kernel
theorem i2848 : instrAt 2848 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2852 : instrAt 2852 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1b#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2856 : instrAt 2856 = some (Instr.bCond (CondCode.HI) 0x0000000000000234#64) := by decide +kernel
theorem i2860 : instrAt 2860 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2864 : instrAt 2864 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2868 : instrAt 2868 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i2872 : instrAt 2872 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2876 : instrAt 2876 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2880 : instrAt 2880 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2884 : instrAt 2884 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000020#64)) := by decide +kernel
theorem i2888 : instrAt 2888 = some (Instr.dataProc3 (RegWidth.W64) (DataProc3Op.MADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x1b#5) (Reg.xzr)) := by decide +kernel
theorem i2892 : instrAt 2892 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0x007#12 false) := by decide +kernel
theorem i2896 : instrAt 2896 = some (Instr.logicalImm (RegWidth.W64) (LogicalOp.AND) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 0xfffffffffffffff8#64) := by decide +kernel
theorem i2900 : instrAt 2900 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0b#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2904 : instrAt 2904 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2908 : instrAt 2908 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x1b#5) 0x00000000000001b4#64) := by decide +kernel
theorem i2912 : instrAt 2912 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000018#64)) := by decide +kernel
theorem i2916 : instrAt 2916 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i2920 : instrAt 2920 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x17#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i2924 : instrAt 2924 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0) := by decide +kernel
theorem i2928 : instrAt 2928 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i2932 : instrAt 2932 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i2936 : instrAt 2936 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2940 : instrAt 2940 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2944 : instrAt 2944 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i2948 : instrAt 2948 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2952 : instrAt 2952 = some (Instr.bl 0xfffffffffffffa58#64) := by decide +kernel
theorem i2956 : instrAt 2956 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x0000000000000224#64) := by decide +kernel
theorem i2960 : instrAt 2960 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x1a#5) 0x0000000000000020#64)) := by decide +kernel
theorem i2964 : instrAt 2964 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2968 : instrAt 2968 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x1b#5) (Reg.gpr 0x1b#5) 0x001#12 false) := by decide +kernel
theorem i2972 : instrAt 2972 = some (Instr.b 0xffffffffffffffc0#64) := by decide +kernel
theorem i2976 : instrAt 2976 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i2980 : instrAt 2980 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i2984 : instrAt 2984 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i2988 : instrAt 2988 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i2992 : instrAt 2992 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i2996 : instrAt 2996 = some (Instr.str (MemWidth.X64) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3000 : instrAt 3000 = some (Instr.b 0x0000000000000158#64) := by decide +kernel
theorem i3004 : instrAt 3004 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) 0x007#12 false) := by decide +kernel
theorem i3008 : instrAt 3008 = some (Instr.bCond (CondCode.NE) 0x0000000000000038#64) := by decide +kernel
theorem i3012 : instrAt 3012 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3016 : instrAt 3016 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x0a#5) (Reg.gpr 0x1b#5) 62 61) := by decide +kernel
theorem i3020 : instrAt 3020 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x19#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3024 : instrAt 3024 = some (Instr.bCond (CondCode.CC) 0x00000000000001b4#64) := by decide +kernel
theorem i3028 : instrAt 3028 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3032 : instrAt 3032 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3036 : instrAt 3036 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i3040 : instrAt 3040 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3044 : instrAt 3044 = some (Instr.bCond (CondCode.HI) 0x0000000000000160#64) := by decide +kernel
theorem i3048 : instrAt 3048 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3052 : instrAt 3052 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0e#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3056 : instrAt 3056 = some (Instr.bCond (CondCode.NE) 0x000000000000019c#64) := by decide +kernel
theorem i3060 : instrAt 3060 = some (Instr.b 0x000000000000005c#64) := by decide +kernel
theorem i3064 : instrAt 3064 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x19#5) 0xffffffffffffffa8#64) := by decide +kernel
theorem i3068 : instrAt 3068 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x19#5) 0x004#12 false) := by decide +kernel
theorem i3072 : instrAt 3072 = some (Instr.bCond (CondCode.CC) 0x0000000000000184#64) := by decide +kernel
theorem i3076 : instrAt 3076 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3080 : instrAt 3080 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) 0x004#12 false) := by decide +kernel
theorem i3084 : instrAt 3084 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0d#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000018#64)) := by decide +kernel
theorem i3088 : instrAt 3088 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3092 : instrAt 3092 = some (Instr.bCond (CondCode.HI) 0x0000000000000130#64) := by decide +kernel
theorem i3096 : instrAt 3096 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0e#5) (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3100 : instrAt 3100 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0e#5) 0x004#12 false) := by decide +kernel
theorem i3104 : instrAt 3104 = some (Instr.bCond (CondCode.CC) 0x0000000000000174#64) := by decide +kernel
theorem i3108 : instrAt 3108 = some (Instr.logicalImm (RegWidth.W64) (LogicalOp.ANDS) (Reg.xzr) (Reg.gpr 0x0e#5) 0x0000000000000003#64) := by decide +kernel
theorem i3112 : instrAt 3112 = some (Instr.bCond (CondCode.NE) 0x0000000000000174#64) := by decide +kernel
theorem i3116 : instrAt 3116 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0e#5) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3120 : instrAt 3120 = some (Instr.bCond (CondCode.HI) 0x0000000000000174#64) := by decide +kernel
theorem i3124 : instrAt 3124 = some (Instr.bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x1b#5) (Reg.gpr 0x0e#5) 2 63) := by decide +kernel
theorem i3128 : instrAt 3128 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x14#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3132 : instrAt 3132 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x1b#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3136 : instrAt 3136 = some (Instr.bCond (CondCode.HI) 0x000000000000011c#64) := by decide +kernel
theorem i3140 : instrAt 3140 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3144 : instrAt 3144 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3148 : instrAt 3148 = some (Instr.bCond (CondCode.HI) 0x00000000000000f8#64) := by decide +kernel
theorem i3152 : instrAt 3152 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0a#5) 0x0000#16 0) := by decide +kernel
theorem i3156 : instrAt 3156 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0a#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3160 : instrAt 3160 = some (Instr.bCond (CondCode.CS) 0x0000000000000030#64) := by decide +kernel
theorem i3164 : instrAt 3164 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0c#5) (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0a#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i3168 : instrAt 3168 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0a#5) 0x001#12 false) := by decide +kernel
theorem i3172 : instrAt 3172 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0d#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3176 : instrAt 3176 = some (Instr.bCond (CondCode.CS) 0x0000000000000018#64) := by decide +kernel
theorem i3180 : instrAt 3180 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0e#5) (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0d#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i3184 : instrAt 3184 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0e#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3188 : instrAt 3188 = some (Instr.bCond (CondCode.CC) 0x0000000000000138#64) := by decide +kernel
theorem i3192 : instrAt 3192 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0a#5) (Reg.xzr) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3196 : instrAt 3196 = some (Instr.b 0xffffffffffffffd8#64) := by decide +kernel
theorem i3200 : instrAt 3200 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x19#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3204 : instrAt 3204 = some (Instr.bCond (CondCode.CC) 0x0000000000000120#64) := by decide +kernel
theorem i3208 : instrAt 3208 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3212 : instrAt 3212 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3216 : instrAt 3216 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x10#5) 0x0000000000000010#64) := by decide +kernel
theorem i3220 : instrAt 3220 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x10#5) (Reg.gpr 0x1c#5) (Reg.gpr 0x17#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3224 : instrAt 3224 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x10#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3228 : instrAt 3228 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1b#5) (AddrMode.Offset (Reg.gpr 0x16#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3232 : instrAt 3232 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 2) := by decide +kernel
theorem i3236 : instrAt 3236 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3240 : instrAt 3240 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i3244 : instrAt 3244 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x18#5) 0x0000#16 0) := by decide +kernel
theorem i3248 : instrAt 3248 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x18#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3252 : instrAt 3252 = some (Instr.bCond (CondCode.CS) 0x000000000000005c#64) := by decide +kernel
theorem i3256 : instrAt 3256 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x00000000000000a8#64)) := by decide +kernel
theorem i3260 : instrAt 3260 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0c#5) (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x18#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i3264 : instrAt 3264 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x18#5) 0x001#12 false) := by decide +kernel
theorem i3268 : instrAt 3268 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x0e#5) (Reg.xzr) (Reg.gpr 0x19#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3272 : instrAt 3272 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x0d#5) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3276 : instrAt 3276 = some (Instr.bCond (CondCode.CS) 0x0000000000000008#64) := by decide +kernel
theorem i3280 : instrAt 3280 = some (Instr.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x0e#5) (AddrMode.RegOffset (Reg.gpr 0x0b#5) (Reg.gpr 0x0d#5) (ExtendType.UXTX) 2)) := by decide +kernel
theorem i3284 : instrAt 3284 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0f#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3288 : instrAt 3288 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3292 : instrAt 3292 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000060#64)) := by decide +kernel
theorem i3296 : instrAt 3296 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64)) := by decide +kernel
theorem i3300 : instrAt 3300 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0001#16 0) := by decide +kernel
theorem i3304 : instrAt 3304 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x11#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64)) := by decide +kernel
theorem i3308 : instrAt 3308 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0f#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64)) := by decide +kernel
theorem i3312 : instrAt 3312 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3316 : instrAt 3316 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3320 : instrAt 3320 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.sp) 0x060#12 false) := by decide +kernel
theorem i3324 : instrAt 3324 = some (Instr.logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x03#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3328 : instrAt 3328 = some (Instr.bl 0xfffffffffffff8e0#64) := by decide +kernel
theorem i3332 : instrAt 3332 = some (Instr.cbz (RegWidth.W64) true (Reg.gpr 0x00#5) 0x00000000000000ac#64) := by decide +kernel
theorem i3336 : instrAt 3336 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x18#5) 0x001#12 false) := by decide +kernel
theorem i3340 : instrAt 3340 = some (Instr.b 0xffffffffffffffa4#64) := by decide +kernel
theorem i3344 : instrAt 3344 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x09#5) (AddrMode.Offset (Reg.sp) 0x0000000000000098#64)) := by decide +kernel
theorem i3348 : instrAt 3348 = some (Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x09#5) 0x001#12 false) := by decide +kernel
theorem i3352 : instrAt 3352 = some (Instr.bCond (CondCode.NE) 0x000000000000001c#64) := by decide +kernel
theorem i3356 : instrAt 3356 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x13#5) 0x0000000000000010#64)) := by decide +kernel
theorem i3360 : instrAt 3360 = some (Instr.cbz (RegWidth.W64) false (Reg.gpr 0x0a#5) 0x0000000000000014#64) := by decide +kernel
theorem i3364 : instrAt 3364 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0b#5) (AddrMode.Offset (Reg.sp) 0x0000000000000090#64)) := by decide +kernel
theorem i3368 : instrAt 3368 = some (Instr.ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000008#64)) := by decide +kernel
theorem i3372 : instrAt 3372 = some (Instr.addSubShift (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0) := by decide +kernel
theorem i3376 : instrAt 3376 = some (Instr.str (MemWidth.X64) (Reg.gpr 0x0c#5) (AddrMode.Offset (Reg.gpr 0x0b#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3380 : instrAt 3380 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0) := by decide +kernel
theorem i3384 : instrAt 3384 = some (Instr.b 0x0000000000000080#64) := by decide +kernel
theorem i3388 : instrAt 3388 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0002#16 0) := by decide +kernel
theorem i3392 : instrAt 3392 = some (Instr.b 0x0000000000000070#64) := by decide +kernel
theorem i3396 : instrAt 3396 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0005#16 0) := by decide +kernel
theorem i3400 : instrAt 3400 = some (Instr.b 0x0000000000000068#64) := by decide +kernel
theorem i3404 : instrAt 3404 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0010#16 0) := by decide +kernel
theorem i3408 : instrAt 3408 = some (Instr.b 0x0000000000000060#64) := by decide +kernel
theorem i3412 : instrAt 3412 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000f#16 0) := by decide +kernel
theorem i3416 : instrAt 3416 = some (Instr.b 0x0000000000000058#64) := by decide +kernel
theorem i3420 : instrAt 3420 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0011#16 0) := by decide +kernel
theorem i3424 : instrAt 3424 = some (Instr.b 0x0000000000000050#64) := by decide +kernel
theorem i3428 : instrAt 3428 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000c#16 0) := by decide +kernel
theorem i3432 : instrAt 3432 = some (Instr.b 0x0000000000000048#64) := by decide +kernel
theorem i3436 : instrAt 3436 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000d#16 0) := by decide +kernel
theorem i3440 : instrAt 3440 = some (Instr.b 0x0000000000000040#64) := by decide +kernel
theorem i3444 : instrAt 3444 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000e#16 0) := by decide +kernel
theorem i3448 : instrAt 3448 = some (Instr.b 0x0000000000000038#64) := by decide +kernel
theorem i3452 : instrAt 3452 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0004#16 0) := by decide +kernel
theorem i3456 : instrAt 3456 = some (Instr.b 0x0000000000000030#64) := by decide +kernel
theorem i3460 : instrAt 3460 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0003#16 0) := by decide +kernel
theorem i3464 : instrAt 3464 = some (Instr.b 0x0000000000000028#64) := by decide +kernel
theorem i3468 : instrAt 3468 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0007#16 0) := by decide +kernel
theorem i3472 : instrAt 3472 = some (Instr.b 0x0000000000000020#64) := by decide +kernel
theorem i3476 : instrAt 3476 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000b#16 0) := by decide +kernel
theorem i3480 : instrAt 3480 = some (Instr.b 0x0000000000000018#64) := by decide +kernel
theorem i3484 : instrAt 3484 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x000a#16 0) := by decide +kernel
theorem i3488 : instrAt 3488 = some (Instr.b 0x0000000000000010#64) := by decide +kernel
theorem i3492 : instrAt 3492 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0009#16 0) := by decide +kernel
theorem i3496 : instrAt 3496 = some (Instr.b 0x0000000000000008#64) := by decide +kernel
theorem i3500 : instrAt 3500 = some (Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0008#16 0) := by decide +kernel
theorem i3504 : instrAt 3504 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64)) := by decide +kernel
theorem i3508 : instrAt 3508 = some (Instr.stp (RegWidth.W64) (Reg.gpr 0x09#5) (Reg.gpr 0x0a#5) (AddrMode.Offset (Reg.gpr 0x15#5) 0x0000000000000000#64)) := by decide +kernel
theorem i3512 : instrAt 3512 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64)) := by decide +kernel
theorem i3516 : instrAt 3516 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64)) := by decide +kernel
theorem i3520 : instrAt 3520 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64)) := by decide +kernel
theorem i3524 : instrAt 3524 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64)) := by decide +kernel
theorem i3528 : instrAt 3528 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64)) := by decide +kernel
theorem i3532 : instrAt 3532 = some (Instr.ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x00000000000000c0#64)) := by decide +kernel
theorem i3536 : instrAt 3536 = some (Instr.ret (Reg.gpr 0x1e#5)) := by decide +kernel

end Ssz.ARM64.ssz_decode_value
